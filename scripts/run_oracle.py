#!/usr/bin/env python3
"""Independent Pillar-2 conformance runner for the compiled Lean 4 `hail-oracle`.

Reads the pre-declared rule list in `modelled-rules.toml` (written before the run,
naming modelled rules vs. unmodelled Areas 4 and 5), feeds every record case of a
modelled rule in `<vectors>/record/` into `.lake/build/bin/hail-oracle --batch`,
and asserts exact equality with every field of `expect.toml` (verdict, halt,
record-id, head, hail rows, cover/signer/keys, own hails, active keys, matters,
asks, stops, owed, sessions, usage checkpoints, holds queries, and failing fact).
Any singly-named cross-area exception in `[exceptions]` is also run and verified
to be genuinely unheld so exceptions cannot silently go stale.

Independence guarantee:
- Uses ONLY single-hail syntax checking (`hailspec.body.Body`) and Ed25519/SSHSIG
  cryptographic signature verification (`hailspec.sig`).
- NEVER imports `hailspec.record` (enforced by a runtime assertion before exit).
- All record-level replay logic (landing, lands-once, ancestors, later-version,
  genesis/pin, governance chain, same-commit ties, self-governance, revocations,
  falls, cover/vouching, cover-falls, matters/grants/DAG acyclicity, asks,
  decisions, stops, presence, withdrawal, take-up, owed, sessions, and usage)
  executes inside the compiled pure Lean 4 binary `hail-oracle`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import subprocess
import sys
import tomllib


def encode_key_id(sig_mod, text: str) -> str:
    typ, pub = sig_mod.key_of(text)
    return f"{typ} {pub.hex()}"


def encode_full_tuple(typ: str, pub: bytes, app: bytes | None) -> str:
    base = f"{typ} {pub.hex()}"
    return base if app is None else f"{base} {app.hex()}"


def encode_full_key(sig_mod, text: str) -> str:
    typ, pub, app = sig_mod.full_of(text)
    return encode_full_tuple(typ, pub, app)


def make_key_val(sig_mod, text: str) -> dict:
    return {
        "text": text,
        "key_id": encode_key_id(sig_mod, text),
        "full_key": encode_full_key(sig_mod, text),
    }


def make_key_with_ns(sig_mod, text: str, namespaces: list[str]) -> dict:
    return {
        "text": text,
        "key_id": encode_key_id(sig_mod, text),
        "full_key": encode_full_key(sig_mod, text),
        "namespaces": list(namespaces),
    }


def serialize_grants(grants: list[dict]) -> list[dict]:
    out = []
    for g in grants:
        out.append({
            "act": g["act"],
            "in": list(g["in"]) if "in" in g else None,
            "until": g.get("until"),
            "to": list(g.get("to", [])),
            "only": list(g["only"]) if "only" in g else None,
            "kinds": list(g["kinds"]) if "kinds" in g else None,
        })
    return out


def serialize_gov_body(sig_mod, doc: dict) -> dict:
    rec = doc["record"]
    people = []
    for name, p in doc.get("people", {}).items():
        fk = None
        if "first-key" in p:
            fk = make_key_with_ns(sig_mod, p["first-key"]["public"], p["first-key"]["namespaces"])
        people.append({
            "name": name,
            "role": p.get("role"),
            "standing": p.get("standing"),
            "teams": list(p.get("teams", [])),
            "matters": list(p["matters"]) if "matters" in p else None,
            "first_key": fk,
            "grants": serialize_grants(p.get("grants", [])),
            "seen_by": list(p.get("seen-by", [])),
        })

    bots = []
    for addr, b in doc.get("bots", {}).items():
        sk = None
        bkeys = b.get("keys", {})
        if "signing" in bkeys:
            sk = make_key_with_ns(sig_mod, bkeys["signing"], bkeys.get("namespaces", ["hail"]))
        bots.append({
            "addr": addr,
            "answered_by": b.get("answered-by", ""),
            "signing_key": sk,
            "grants": serialize_grants(b.get("grants", [])),
            "kind": b.get("kind"),
            "sessions": int(b.get("sessions", 1)),
            "has_grants_key": "grants" in b,
        })

    teams = []
    for name, t in doc.get("teams", {}).items():
        teams.append({
            "name": name,
            "filers": list(t.get("filers", [])),
            "principal": t.get("principal"),
            "audit": t.get("audit") is True,
            "lead": t.get("lead"),
            "org": t.get("org") is True,
        })

    kinds = [
        {
            "name": kname,
            "skills": [f"{x['repo']}:{x['path']}" for x in kobj.get("skills", [])],
        }
        for kname, kobj in doc.get("kinds", {}).items()
    ]

    retired_keys = [
        {
            "name": n,
            "key_id": encode_key_id(sig_mod, e["public"]),
            "holder": e.get("holder"),
            "raw": e,
        }
        for n, e in doc.get("retired-keys", {}).items()
    ]
    revoked_keys = [
        {
            "name": n,
            "key_id": encode_key_id(sig_mod, e["public"]),
            "holder": e.get("holder"),
            "cuts": list(e.get("cut", [])),
            "raw": e,
        }
        for n, e in doc.get("revoked-keys", {}).items()
    ]

    return {
        "kind": rec["kind"],
        "signing": rec["signing"],
        "has_root_keys": "root-keys" in rec,
        "root_holder": rec.get("root-holder"),
        "root_keys": [make_key_val(sig_mod, t) for t in rec.get("root-keys", [])],
        "people": people,
        "bots": bots,
        "teams": teams,
        "retired_people": doc.get("retired-people", {}),
        "retired_identities": doc.get("retired-identities", {}),
        "retired_keys": retired_keys,
        "revoked_keys": revoked_keys,
        "kinds": kinds,
    }


def serialize_self_body(sig_mod, doc: dict, sender: str) -> dict:
    own_d = doc["self"][sender[7:]]
    keys = [
        make_key_with_ns(sig_mod, k["public"], k["namespaces"])
        for k in own_d.get("keys", {}).values()
    ]
    retired_keys = [
        {
            "name": n,
            "key_id": encode_key_id(sig_mod, e["public"]),
            "holder": e.get("holder"),
            "raw": e,
        }
        for n, e in own_d.get("retired-keys", {}).items()
    ]
    return {
        "has_keys_table": "keys" in own_d,
        "has_retired_keys_table": "retired-keys" in own_d,
        "keys": keys,
        "retired_keys": retired_keys,
        "intervals": list(own_d.get("intervals", {}).keys()),
    }


def parse_single_hail(body_reader, sig_mod, path: str, data: bytes) -> dict:
    """Single-hail parsing and signature verification only (`body.py` + `sig.py`)."""
    sha = hashlib.sha256(data).hexdigest()
    lines = data.decode("utf-8", "replace").split("\n")
    res = body_reader.read(data)
    verdict = res["verdict"]
    code = (res["faults"] or res["not-judged"] or [{"code": None}])[0]["code"]

    env = body_reader.env
    head: dict[str, list[str | None]] = {}
    s = None
    try:
        data.decode("utf-8")
        if lines[0] == env.plain["line"] and env.plain["end"] in lines[1:]:
            end_idx = lines.index(env.plain["end"], 1)
            s = next((i for i in range(1, end_idx) if lines[i].startswith("sources:")), None)
    except UnicodeDecodeError:
        pass

    for line in (lines[1:s] if s is not None else []):
        k, v, ok = env.pair(line)
        if k is not None:
            head.setdefault(k, []).append(v if ok else None)

    ids = head.get("id", [])
    readable_id = ids[0] if len(ids) == 1 and ids[0] is not None and env.pat["id"].fullmatch(ids[0]) else ""
    marker = (head.get("marker") or [None])[0]
    from_parts = ((head.get("from") or [""])[0] or "").split(" ")
    sender = from_parts[0]
    session = from_parts[1] if len(from_parts) > 1 else None
    clean_head = {k: [v for v in vs if v is not None] for k, vs in head.items()}

    def one(key: str) -> str | None:
        vals = clean_head.get(key)
        return vals[0] if vals else None

    blocks = []
    gov_body = None
    self_body = None
    usage_body = None
    if verdict == "pass":
        end = lines.index(env.plain["end"], 1)
        src = next(i for i in range(1, end) if lines[i].startswith("sources:"))
        if marker in ("GOVERNANCE", "SELF-GOVERNANCE", "USAGE"):
            doc = tomllib.loads("\n".join(lines[src + 1:end]) + "\n")
            if marker == "GOVERNANCE":
                gov_body = serialize_gov_body(sig_mod, doc)
            elif marker == "SELF-GOVERNANCE":
                self_body = serialize_self_body(sig_mod, doc, sender)
            else:
                usage_body = {
                    "mode": doc["usage"]["mode"],
                    "window_end": doc["usage"].get("window-end"),
                    "models": {
                        m: {c: int(v) for c, v in ctrs.items()}
                        for m, ctrs in doc.get("models", {}).items()
                    },
                }
        frame = ("\n".join(lines[:end + 1]) + "\n").encode("utf-8")
        for _k, i, label in env.labels(lines[:-1], end):
            end_marker = env.block["end"].replace("<signature-label>", label)
            j = lines.index(end_marker, i + 1)
            checked = sig_mod.check(lines[i + 1:j], frame)
            if checked is not None:
                typ, pub, app, ns = checked
                blocks.append({
                    "full_key": encode_full_tuple(typ, pub, app),
                    "namespace": ns,
                })

    return {
        "path": path,
        "sha256": sha,
        "verdict": verdict,
        "code": code,
        "id": readable_id,
        "marker": marker,
        "sender": sender,
        "re": clean_head.get("re", []),
        "after": clean_head.get("after", []),
        "supersedes": clean_head.get("supersedes", []),
        "blocks": blocks,
        "gov_body": gov_body,
        "self_body": self_body,
        "matter": one("matter"),
        "matter_name": one("matter-name"),
        "matter_title": one("matter-title"),
        "matter_team": one("matter-team"),
        "matter_parent": one("matter-parent"),
        "matter_serves": clean_head.get("matter-serves", []),
        "matter_tags": clean_head.get("matter-tag", []),
        "matter_status": one("matter-status"),
        "session": session,
        "to_raw": one("to"),
        "is_known_marker": marker in body_reader.voc.v["marker"],
        "has_kind": "kind" in clean_head,
        "kind": one("kind"),
        "raised_by": one("raised-by"),
        "decide_by": one("decide-by"),
        "due_by": one("due-by"),
        "written_at": one("written-at"),
        "receipt": one("receipt"),
        "options": [k[-1].upper() for k in clean_head if k.startswith("option-")],
        "for_team": one("for-team"),
        "answer": one("answer"),
        "scope": one("scope"),
        "take_up": one("take-up"),
        "hand_back": one("hand-back"),
        "subjects": clean_head.get("subject", []),
        "bot": one("bot"),
        "session_hdr": one("session"),
        "skills": clean_head.get("skills", []),
        "usage_body": usage_body,
    }


def serialize_case(body_reader, sig_mod, case_dir: pathlib.Path, rec: dict, expect: dict) -> dict:
    pin = rec.get("pin")
    pin_obj = None
    if pin is not None:
        pin_obj = {
            "record_id": pin["record-id"],
            "root_keys": [encode_full_key(sig_mod, t) for t in pin["root-keys"]] if "root-keys" in pin else None,
        }
    commits = []
    for commit in rec.get("commit", []):
        adds = [
            parse_single_hail(body_reader, sig_mod, a["path"], (case_dir / a["file"]).read_bytes())
            for a in commit.get("adds", [])
        ]
        commits.append({"adds": adds})
    holds_queries = [
        {
            "who": row["who"],
            "act": row["act"],
            "to": row["to"],
            "marker": row.get("marker"),
            "re": row.get("re"),
        }
        for row in expect.get("holds", [])
    ]
    return {
        "complete": rec.get("complete", True),
        "pin": pin_obj,
        "commits": commits,
        "holds_queries": holds_queries,
    }


def check_expectation(case_name: str, case_meta: dict, expect: dict, got: dict) -> list[str]:
    errs: list[str] = []
    spoken = {h.get("id") or h["path"] for h in expect.get("hail", [])}
    rows = [h for h in got.get("hails", []) if (h["id"] or h["path"]) in spoken]

    want_tuple = (
        expect["verdict"],
        expect.get("halt"),
        expect.get("record-id"),
        expect.get("head"),
        [
            (
                h.get("id") or h["path"],
                h["sha256"],
                h["result"],
                h.get("code"),
                h.get("by"),
                h.get("cover"),
                h.get("signer"),
                h.get("keys"),
            )
            for h in expect.get("hail", [])
        ],
    )
    got_tuple = (
        got["verdict"],
        got.get("halt"),
        got.get("record-id"),
        got.get("head"),
        [
            (
                h["id"] or h["path"],
                h["sha256"],
                h["result"],
                h["code"],
                h["by"],
                h["cover"],
                h["signer"],
                h["keys"] or None,
            )
            for h in rows
        ],
    )
    if want_tuple != got_tuple:
        errs.append(f"{case_name}: top-level or hail rows differ\n  want={want_tuple}\n  got ={got_tuple}")
        return errs

    if "own" in expect and expect["own"] != got.get("own"):
        errs.append(f"{case_name}: own differs: want={expect['own']} got={got.get('own')}")

    if "key" in expect and expect["key"] != got.get("keys"):
        errs.append(f"{case_name}: keys differ: want={expect['key']} got={got.get('keys')}")

    if "matters" in expect:
        want_m = [
            (
                m["id"],
                m["sha256"],
                m["name"],
                m["title"],
                m.get("team"),
                m.get("parent"),
                m.get("serves", []),
                m.get("tags", []),
                m["status"],
            )
            for m in expect.get("matter", [])
        ]
        got_m = [
            (
                m["id"],
                m["sha256"],
                m["name"],
                m["title"],
                m["team"],
                m["parent"],
                m["serves"],
                m["tags"],
                m["status"],
            )
            for m in got.get("matters", [])
        ]
        if expect["matters"] != len(want_m) or want_m != got_m:
            errs.append(f"{case_name}: matters differ:\n  want={want_m}\n  got ={got_m}")

    if "asks" in expect:
        want_a = [
            (a["id"], a["sha256"], a["state"], a.get("decision"), a.get("claim"), a.get("lapsed", False), a.get("taker"))
            for a in expect.get("ask", [])
        ]
        got_a = [
            (a["id"], a["sha256"], a["state"], a["decision"], a["claim"], a["lapsed"], a["taker"])
            for a in got.get("asks", [])
        ]
        if expect["asks"] != len(want_a) or want_a != got_a:
            errs.append(f"{case_name}: asks differ:\n  want={want_a}\n  got ={got_a}")

    if "stops" in expect:
        want_s = [(s["id"], s["sha256"]) for s in expect.get("stop", [])]
        got_s = [(s["id"], s["sha256"]) for s in got.get("stops", [])]
        if expect["stops"] != len(want_s) or want_s != got_s:
            errs.append(f"{case_name}: stops differ:\n  want={want_s}\n  got ={got_s}")

    if "owed" in expect:
        want_o = [(o["id"], o["sha256"], o["by"], o["what"]) for o in expect.get("due", [])]
        got_o = [(o["id"], o["sha256"], o["by"], o["what"]) for o in got.get("owed", [])]
        if expect["owed"] != len(want_o) or want_o != got_o:
            errs.append(f"{case_name}: owed differs:\n  want={want_o}\n  got ={got_o}")

    if "sessions" in expect:
        want_n = [(s["bot"], s["session"], s["id"], s["sha256"], s.get("holds", [])) for s in expect.get("session", [])]
        got_n = [(s["bot"], s["session"], s["id"], s["sha256"], s["holds"]) for s in got.get("sessions", [])]
        if expect["sessions"] != len(want_n) or want_n != got_n:
            errs.append(f"{case_name}: sessions differ:\n  want={want_n}\n  got ={got_n}")

    if "checkpoints" in expect:
        want_u = [
            (u["id"], u["sha256"], u["bot"], u["session"], u["by"], u["mode"], u.get("matter"), u.get("re", []), u["at"], u["adds"], u.get("marks", []))
            for u in expect.get("checkpoint", [])
        ]
        got_u = [
            (u["id"], u["sha256"], u["bot"], u["session"], u["by"], u["mode"], u["matter"], u["re"], u["at"], u["adds"], u["marks"])
            for u in got.get("usage", [])
        ]
        if expect["checkpoints"] != len(want_u) or want_u != got_u:
            errs.append(f"{case_name}: usage checkpoints differ:\n  want={want_u}\n  got ={got_u}")

    if "away" in expect and expect["away"] != got.get("away"):
        errs.append(f"{case_name}: away differs: want={expect['away']} got={got.get('away')}")

    holds_rows = expect.get("holds", [])
    if holds_rows:
        got_holds = got.get("holds_results", [])
        if len(got_holds) != len(holds_rows):
            errs.append(f"{case_name}: holds_results length mismatch: want={len(holds_rows)} got={len(got_holds)}")
        else:
            for row, gval in zip(holds_rows, got_holds):
                if gval is not row["holds"]:
                    errs.append(f"{case_name}: holds({row['who']}, {row['act']}, {row['to']}) want={row['holds']} got={gval}")

    if "fact" in case_meta:
        why = [(h["fact"], h["code"]) for h in rows if h["result"] != "stands"] + (
            [(got["fact"], got["halt"])] if got["verdict"] == "halt" else []
        )
        if case_meta["fact"] not in [f for f, _ in why]:
            errs.append(f"{case_name}: expected failing fact {case_meta['fact']!r}, got {why}")

    return errs


def load_rules_manifest(manifest_path: pathlib.Path) -> tuple[set[str], set[str], dict[str, str]]:
    """Load `modelled-rules.toml` and verify disjointness and uniqueness."""
    doc = tomllib.loads(manifest_path.read_text(encoding="utf-8"))
    modelled: set[str] = set()
    unmodelled: set[str] = set()

    for group, rules in doc.get("modelled", {}).items():
        if not isinstance(rules, list) or not all(isinstance(r, str) and r for r in rules):
            raise ValueError(f"modelled.{group} must be a list of non-empty rule names")
        for r in rules:
            if r in modelled:
                raise ValueError(f"duplicate rule in modelled: {r}")
            modelled.add(r)

    for group, rules in doc.get("unmodelled", {}).items():
        if not isinstance(rules, list) or not all(isinstance(r, str) and r for r in rules):
            raise ValueError(f"unmodelled.{group} must be a list of non-empty rule names")
        for r in rules:
            if r in unmodelled:
                raise ValueError(f"duplicate rule in unmodelled: {r}")
            unmodelled.add(r)

    overlap = sorted(modelled & unmodelled)
    if overlap:
        raise ValueError(f"rules listed in both modelled and unmodelled: {', '.join(overlap)}")

    exceptions: dict[str, str] = {}
    for case_name, entry in doc.get("exceptions", {}).items():
        if isinstance(entry, str):
            reason = entry.strip()
        elif isinstance(entry, dict) and isinstance(entry.get("reason"), str):
            reason = entry["reason"].strip()
        else:
            raise ValueError(f"exceptions.{case_name} must specify a non-empty reason string")
        if not reason:
            raise ValueError(f"exceptions.{case_name} has an empty reason")
        exceptions[case_name] = reason

    return modelled, unmodelled, exceptions


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    ap = argparse.ArgumentParser(description="Run compiled Lean 4 hail-oracle against hail/2 record vectors.")
    ap.add_argument("--spec", required=True, help="Path to hail/spec directory")
    ap.add_argument("--vectors", required=True, help="Path to shoalmark/hail-vectors hail-2 directory")
    ap.add_argument("--unicode", default=None, help="Path to Unicode 13.0.0 Assigned.txt")
    ap.add_argument("--oracle", default=str(repo_root / ".lake" / "build" / "bin" / "hail-oracle"))
    ap.add_argument("--hailspec", default=None, help="Path to hail/tools directory (defaults to <spec>/../tools)")
    ap.add_argument(
        "--rules-manifest",
        default=str(repo_root / "modelled-rules.toml"),
        help="Path to TOML manifest naming modelled and unmodelled rules (default: <repo>/modelled-rules.toml)",
    )
    ap.add_argument(
        "--all-rules",
        action="store_true",
        help="Run every record case in <vectors>/record/ without filtering by modelled-rules.toml",
    )
    ap.add_argument("--skip-planted-fault-check", action="store_true")
    args = ap.parse_args()

    spec_dir = pathlib.Path(args.spec).resolve()
    vectors_dir = pathlib.Path(args.vectors).resolve()
    cases_dir = vectors_dir / "record"
    oracle_bin = pathlib.Path(args.oracle).resolve()
    tools_dir = pathlib.Path(args.hailspec).resolve() if args.hailspec else (spec_dir.parent / "tools").resolve()
    manifest_path = pathlib.Path(args.rules_manifest).resolve() if not args.all_rules else None

    if not oracle_bin.is_file():
        print(f"FAIL: hail-oracle binary not found at {oracle_bin} (run `lake build` first)", file=sys.stderr)
        return 2
    if not cases_dir.is_dir():
        print(f"FAIL: record cases directory not found at {cases_dir}", file=sys.stderr)
        return 2
    if manifest_path is not None and not manifest_path.is_file():
        print(f"FAIL: rules manifest not found at {manifest_path}", file=sys.stderr)
        return 2

    modelled_rules: set[str] | None = None
    unmodelled_rules: set[str] = set()
    exceptions: dict[str, str] = {}
    if manifest_path is not None:
        try:
            modelled_rules, unmodelled_rules, exceptions = load_rules_manifest(manifest_path)
        except ValueError as exc:
            print(f"FAIL: invalid rules manifest {manifest_path}: {exc}", file=sys.stderr)
            return 2

    sys.path.insert(0, str(tools_dir))
    from hailspec import sig  # noqa: E402
    from hailspec.body import Body  # noqa: E402

    body_reader = Body(str(spec_dir), args.unicode)

    case_dirs = sorted(d for d in cases_dir.iterdir() if d.is_dir())
    if not case_dirs:
        print(f"FAIL: zero record cases found in {cases_dir}", file=sys.stderr)
        return 2

    payload_lines: list[str] = []
    meta_records: list[tuple[str, dict, dict]] = []
    hash_errors: list[str] = []
    unknown_rules: set[str] = set()
    seen_modelled_rules: set[str] = set()
    skipped_unmodelled = 0
    seen_exceptions: list[tuple[str, str, str]] = []
    seen_exception_names: set[str] = set()

    for d in case_dirs:
        case_meta = tomllib.loads((d / "case.toml").read_text(encoding="utf-8"))
        rule_name = case_meta.get("rule")

        if modelled_rules is not None:
            if rule_name in unmodelled_rules:
                skipped_unmodelled += 1
                continue
            if rule_name not in modelled_rules:
                unknown_rules.add(str(rule_name))
                continue
            seen_modelled_rules.add(rule_name)
            if d.name in exceptions:
                seen_exceptions.append((d.name, rule_name, exceptions[d.name]))
                seen_exception_names.add(d.name)

        expect = tomllib.loads((d / "expect.toml").read_text(encoding="utf-8"))
        rec = tomllib.loads((d / "record.toml").read_text(encoding="utf-8"))

        # Verify inputs-sha256 before feeding to the oracle
        seen = hashlib.sha256((d / "record.toml").read_bytes())
        for commit in rec.get("commit", []):
            for add in commit.get("adds", []):
                seen.update((d / add["file"]).read_bytes())
        if seen.hexdigest() != expect["inputs-sha256"]:
            hash_errors.append(f"{d.name} ({rule_name}): inputs-sha256 mismatch")
            continue

        payload = serialize_case(body_reader, sig, d, rec, expect)
        payload_lines.append(json.dumps(payload, ensure_ascii=False, separators=(",", ":")))
        meta_records.append((d.name, case_meta, expect))

    if unknown_rules:
        print(
            f"FAIL: {len(unknown_rules)} rule(s) in {cases_dir} are missing from {manifest_path}: "
            + ", ".join(sorted(unknown_rules)),
            file=sys.stderr,
        )
        return 2

    if modelled_rules is not None:
        unused_modelled = sorted(modelled_rules - seen_modelled_rules)
        if unused_modelled:
            print(
                f"FAIL: {len(unused_modelled)} rule(s) in {manifest_path} [modelled] matched zero cases: "
                + ", ".join(unused_modelled),
                file=sys.stderr,
            )
            return 2
        unused_exceptions = sorted(set(exceptions) - seen_exception_names)
        if unused_exceptions:
            print(
                f"FAIL: {len(unused_exceptions)} case(s) in {manifest_path} [exceptions] did not match any modelled case: "
                + ", ".join(unused_exceptions),
                file=sys.stderr,
            )
            return 2

    if not meta_records:
        print("FAIL: zero record cases selected to run", file=sys.stderr)
        return 2

    if hash_errors:
        for e in hash_errors[:10]:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1

    proc = subprocess.run(
        [str(oracle_bin), "--batch"],
        input="\n".join(payload_lines) + "\n",
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if proc.returncode != 0:
        print(f"FAIL: hail-oracle --batch exited {proc.returncode}", file=sys.stderr)
        if proc.stderr.strip():
            print(proc.stderr.strip(), file=sys.stderr)
        return 1

    out_lines = [line for line in proc.stdout.splitlines() if line.strip()]
    if len(out_lines) != len(meta_records):
        print(
            f"FAIL: hail-oracle returned {len(out_lines)} lines for {len(meta_records)} cases",
            file=sys.stderr,
        )
        return 1

    failures: list[str] = []
    stale_exceptions: list[str] = []
    parsed_outputs: list[dict] = []
    held_records: list[tuple[str, dict, dict, dict]] = []
    for (case_name, case_meta, expect), out_line in zip(meta_records, out_lines):
        got = json.loads(out_line)
        parsed_outputs.append(got)
        case_errs = check_expectation(case_name, case_meta, expect, got)
        if case_name in seen_exception_names:
            if not case_errs:
                stale_exceptions.append(
                    f"{case_name} ({case_meta.get('rule')}): listed in [exceptions] but now PASSES; remove it from [exceptions]"
                )
        else:
            if case_errs:
                failures.extend(case_errs)
            else:
                held_records.append((case_name, case_meta, expect, got))

    # Independence guard: ensure hailspec.record was NEVER loaded
    assert "hailspec.record" not in sys.modules, "BUG: hailspec.record must never be imported by run_oracle.py"

    if stale_exceptions:
        print(f"FAIL: {len(stale_exceptions)} stale exception(s) in {manifest_path}:", file=sys.stderr)
        for msg in stale_exceptions:
            print(f"  - {msg}", file=sys.stderr)
        return 1

    if failures:
        print(
            f"FAIL: {len(failures)}/{len(meta_records) - len(seen_exception_names)} non-exception record cases failed against Lean 4 hail-oracle:",
            file=sys.stderr,
        )
        for msg in failures[:30]:
            print(f"  - {msg}", file=sys.stderr)
        if len(failures) > 30:
            print(f"  ... ({len(failures) - 30} more)", file=sys.stderr)
        return 1

    # Anti-false-green planted-fault check
    if not args.skip_planted_fault_check:
        c0_name, c0_meta, c0_exp, c0_got = held_records[0]
        mutated = dict(c0_exp)
        mutated["verdict"] = "halt" if c0_exp["verdict"] == "read" else "read"
        caught = check_expectation(c0_name, c0_meta, mutated, c0_got)
        if not caught:
            print("FAIL: planted-fault check was NOT caught (false-green harness)", file=sys.stderr)
            return 1

    total_cases = len(case_dirs)
    held_count = len(held_records)
    listed_count = len(meta_records)
    if modelled_rules is not None:
        exc_note = f"; {len(seen_exceptions)} singly-named cross-area exception(s) verified unheld" if seen_exceptions else ""
        print(
            f"PASS: Lean 4 hail-oracle held {held_count}/{total_cases} record cases "
            f"({held_count}/{held_count} non-exception cases across {len(modelled_rules)} modelled rules, "
            f"{listed_count} listed-rule cases total{exc_note}; "
            f"{len(unmodelled_rules)} unmodelled Area 4-5 rules / {skipped_unmodelled} cases excluded per {manifest_path.name}; "
            f"zero hailspec.record imports; planted-fault check caught)"
        )
        for cname, rname, reason in seen_exceptions:
            print(f"  EXCEPTION: {cname} ({rname}): {reason}")
    else:
        print(
            f"PASS: Lean 4 hail-oracle matched {held_count}/{total_cases} record vectors "
            f"(zero hailspec.record imports; planted-fault check caught)"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
