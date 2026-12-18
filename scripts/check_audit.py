#!/usr/bin/env python3
"""Fail-closed static hygiene and axiom audit check for HailProofs.

Checks:
1. Every tracked/workspace .lean file (excluding .lake/) contains no
   sorry, sorryAx, admit, native_decide, unsafe, @[implemented_by ...],
   or custom axiom declarations outside comments and string literals.
2. Audit.lean contains only `import HailProofs` and `#print axioms <Name>`
   statements outside comments.
3. `lake env lean Audit.lean` exits 0 with empty stderr, prints an axiom
   report for every `#print axioms` target in Audit.lean, and depends
   exclusively on Lean's standard foundational axioms:
   {propext, Classical.choice, Quot.sound}.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})

FORBIDDEN_TOKENS = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("custom axiom", re.compile(r"(?m)^\s*(?:(?:private|protected|noncomputable|local|scoped)\s+)*axiom\b")),
)

PRINT_AXIOMS_RE = re.compile(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$")
NO_AXIOMS_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")
DEPENDS_AXIOMS_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
NAMESPACE_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.']+)\s*$")
END_RE = re.compile(r"^end\s+([A-Za-z0-9_.']+)\s*$")
PUBLIC_THEOREM_RE = re.compile(r"^(?:protected\s+)?theorem\s+([A-Za-z0-9_.']+)")


def discover_public_theorems(root: Path) -> list[str]:
    """Discover every non-private `theorem` declaration under HailProofs/*.lean."""
    found: list[str] = []
    hp_dir = root / "HailProofs"
    if not hp_dir.is_dir():
        return found
    for path in sorted(hp_dir.glob("*.lean")):
        cleaned = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        stack: list[str] = []
        for raw_line in cleaned.splitlines():
            line = raw_line.rstrip()
            m_ns = NAMESPACE_RE.match(line)
            if m_ns:
                stack.append(m_ns.group(1))
                continue
            m_end = END_RE.match(line)
            if m_end and stack and stack[-1] == m_end.group(1):
                stack.pop()
                continue
            m_thm = PUBLIC_THEOREM_RE.match(line)
            if m_thm:
                full_name = ".".join(stack + [m_thm.group(1)])
                found.append(full_name)
    return found


def strip_lean_comments_and_strings(text: str) -> str:
    """Replace Lean comments (-- and nested /- -/) and string literals with spaces, preserving newlines."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def find_lean_files(root: Path) -> list[Path]:
    files: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in {".lake", ".git", "build"})
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                files.append(Path(dirpath) / fn)
    return files


def check_static_hygiene(root: Path) -> tuple[list[Path], list[str], list[str]]:
    errors: list[str] = []
    lean_files = find_lean_files(root)
    if not lean_files:
        errors.append("no .lean files found")
        return lean_files, [], errors

    audit_targets: list[str] = []

    for path in lean_files:
        rel = path.relative_to(root).as_posix()
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)

        for label, rx in FORBIDDEN_TOKENS:
            for m in rx.finditer(cleaned):
                lineno = cleaned.count("\n", 0, m.start()) + 1
                errors.append(f"{rel}:{lineno}: forbidden {label} token")

        if rel == "Audit.lean":
            for lineno, line in enumerate(cleaned.splitlines(), start=1):
                stripped = line.strip()
                if not stripped:
                    continue
                if stripped == "import HailProofs":
                    continue
                m = PRINT_AXIOMS_RE.match(stripped)
                if m:
                    audit_targets.append(m.group(1))
                else:
                    errors.append(f"Audit.lean:{lineno}: unexpected non-audit statement: {stripped!r}")

    if not audit_targets:
        errors.append("Audit.lean declares zero #print axioms checks")

    public_theorems = discover_public_theorems(root)
    audit_set = set(audit_targets)
    missing_from_audit = [t for t in public_theorems if t not in audit_set]
    if missing_from_audit:
        errors.append(
            f"Audit.lean omits {len(missing_from_audit)} public theorem(s): "
            + ", ".join(missing_from_audit[:10])
            + (" ..." if len(missing_from_audit) > 10 else "")
        )

    return lean_files, audit_targets, errors


def check_axiom_audit(root: Path, expected_targets: list[str]) -> tuple[int, list[str]]:
    errors: list[str] = []
    proc = subprocess.run(
        ["lake", "env", "lean", "Audit.lean"],
        cwd=str(root),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if proc.returncode != 0:
        errors.append(f"`lake env lean Audit.lean` exited {proc.returncode}")
        if proc.stderr.strip():
            errors.append(f"stderr:\n{proc.stderr.strip()}")
        if proc.stdout.strip():
            errors.append(f"stdout:\n{proc.stdout.strip()}")
        return 0, errors

    if proc.stderr.strip():
        errors.append(f"`lake env lean Audit.lean` produced unexpected stderr:\n{proc.stderr.strip()}")

    # Lean pretty-prints long `#print axioms` lines wrapped inside `[...]` across indented lines.
    # Rejoin only genuine continuation lines inside an open `[` bracket, keeping strict fail-closed parsing.
    logical_lines: list[str] = []
    for raw_line in proc.stdout.splitlines():
        s = raw_line.strip()
        if not s:
            continue
        if logical_lines and "[" in logical_lines[-1] and not logical_lines[-1].endswith("]"):
            logical_lines[-1] = logical_lines[-1] + " " + s
        else:
            logical_lines.append(s)

    seen: dict[str, set[str]] = {}
    for s in logical_lines:
        m_none = NO_AXIOMS_RE.match(s)
        if m_none:
            name = m_none.group(1)
            seen[name] = set()
            continue
        m_dep = DEPENDS_AXIOMS_RE.match(s)
        if m_dep:
            name = m_dep.group(1)
            raw_list = m_dep.group(2).strip()
            axioms = {tok.strip() for tok in raw_list.split(",") if tok.strip()} if raw_list else set()
            bad = sorted(axioms - ALLOWED_AXIOMS)
            if bad:
                errors.append(f"{name}: disallowed axioms: {', '.join(bad)}")
            seen[name] = axioms
            continue
        errors.append(f"unrecognized Audit.lean output line: {s!r}")

    for target in expected_targets:
        if target not in seen:
            errors.append(f"missing axiom report for Audit.lean target: {target}")

    return len(seen), errors


def main() -> int:
    root = Path(__file__).resolve().parent.parent

    toolchain_path = root / "lean-toolchain"
    if not toolchain_path.is_file():
        print("FAIL: lean-toolchain missing", file=sys.stderr)
        return 1
    toolchain = toolchain_path.read_text(encoding="utf-8").strip()
    if not toolchain.startswith("leanprover/lean4:v"):
        print(f"FAIL: unexpected lean-toolchain value: {toolchain!r}", file=sys.stderr)
        return 1

    lean_files, targets, static_errors = check_static_hygiene(root)
    audited_count, audit_errors = check_axiom_audit(root, targets)
    all_errors = static_errors + audit_errors

    if all_errors:
        for err in all_errors:
            print(f"FAIL: {err}", file=sys.stderr)
        return 1

    print(
        f"ok: toolchain={toolchain}; static hygiene clean across {len(lean_files)} .lean files; "
        f"{audited_count}/{len(targets)} audited theorems depend only on standard axioms"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
