# `hail-proofs` — Lean 4 State-Machine Proof Kernels & Executable Oracle for `hail/2`

Machine-checked safety proofs, executable refinement theorems, and a compiled pure Lean 4
executable replay oracle for `hail/2` (`rules-version = 1`), built against joined
`rules-1.toml` for **Areas 1, 2, and 3** (governing chain, keys, self-governance,
cover/vouching, matters, asks/decisions, stops, presence, withdrawal, take-up, owed,
claims, sessions, usage checkpoints, and `amendment-filers-and-cap`).

- **Pure Lean 4 (`Init` only):** zero external dependencies (no Mathlib), builds in seconds.
- **Pinned toolchain:** `lean-toolchain` (`leanprover/lean4:v4.36.0`).
- **Proof hygiene:** zero `sorry`, zero `native_decide`, zero `unsafe`, zero custom `axiom`s;
  `scripts/check_audit.py` enforces that **every** public theorem in `HailProofs/*.lean`
  (all 150) is listed in `Audit.lean` and depends only on Lean's standard foundational axioms
  (`propext`, `Classical.choice`, `Quot.sound` at most).
- **Repository:** `shoalmark/hail-proofs` (Pillar 2 formal proof and executable oracle companion
  to `shoalmark/hail` and `shoalmark/hail-vectors`).

## What This Package Proves — and What It Does Not Prove Yet

This package ships with `hail v0.2.0` (`hail/2-draft`, `rules-version = 1`) with an explicit
boundary between what is machine-checked and what is not:

- **What IS proved in Lean 4:**
  - **150 public theorems** across `Kernel1Landing`, `Kernel2Governance`, `Kernel3Matters`,
    `Kernel4AsksAndSessions`, and `OracleRefinement`, partitioned into **Kind 1**, **Kind 2**,
    and **Kind 3** below.
  - **Differential conformance on the compiled Lean 4 executable oracle (`hail-oracle`):**
    checked by `scripts/run_oracle.py` against the pre-declared rule manifest
    [`modelled-rules.toml`](modelled-rules.toml), holding **616 out of 786** record cases in
    the published `hail-2` vector suite (`shoalmark/hail-vectors@v0.2.0`, `SHA256SUMS-hail-2`, SHA-256
    `314852aa443127c5ed0b2a5a978a9965496e44a1bb23cdba15fea972a5ce897a`, prefix `314852aa`).
- **What is NOT proved yet (explicitly outside this release's formal scope):**
  - **Areas 4 and 5 of `rules-1.toml` (23 rules, 161 record cases) are NOT modelled yet** in
    `Oracle.lean` or Kernels 1–4: code review/submissions/verdicts/merge-claims (Area 4) and
    redactions/tombstones, record tree layout/path checks, merge commits, file-mutation checks,
    profiles, asset pictures, and history-rewrite pin (Area 5). All 23 unmodelled rules are
    listed below and in `modelled-rules.toml`.
  - **9 singly-named cases of modelled rules** are unheld because each specifically tests a
    cross-area interaction with unmodelled Area 4 or Area 5; every one is named singly below
    with its exact reason.
  - **Kind 3 standalone model proofs** are proved over abstract Lean models of `rules-1.toml`
    and are not yet refinement-bridged to `Oracle.lean` (see the Kind 1 / 2 / 3 table below).
  - **External trusted computing base (never proved by Lean 4):** the Rust compiler and
    `shoalmark/rust` implementation binary (verified separately by differential parity against
    all 786 record vectors), OpenSSH/FIDO2 cryptographic verification (`hailspec.sig`),
    single-hail envelope/body parsing (`hailspec.body`), Git transport/storage, and the Lean 4
    compiler/runtime itself.
  - **Protocol lock condition:** the final lock of `hail/2` waits until the Lean 4 oracle
    models and holds the entire 786-case record suite (Areas 1–5).

## Record Vector Coverage (`616 / 786` Held)

Suite: `shoalmark/hail-vectors@v0.2.0` (`hail-2/record`), verified against
`SHA256SUMS-hail-2` (`314852aa443127c5ed0b2a5a978a9965496e44a1bb23cdba15fea972a5ce897a`,
prefix `314852aa`, **786** record cases across **111** rules).

The rule partition in [`modelled-rules.toml`](modelled-rules.toml) is written before the run
from the Areas 1–3 vs. Areas 4–5 boundary of `rules-1.toml` (never derived from which cases
pass). `scripts/run_oracle.py` fails closed if any rule in `<vectors>/record/` is absent from
`modelled-rules.toml`, if any non-exception case of a listed modelled rule fails, or if any
listed exception starts passing unexpectedly.

| Bucket | Rules | Cases | Status |
|---|---:|---:|---|
| Modelled rules (Areas 1, 2, 3) — held | 88 | **616** | **PASS (`616/616`)** |
| Modelled rules — singly-named cross-area exceptions (Area 4/5 interaction) | *(within the 88 above)* | **9** | Explicitly listed below & verified unheld |
| Unmodelled rules (Area 4: review & merge) | 11 | **66** | Not modelled yet |
| Unmodelled rules (Area 5: redaction & record tree) | 12 | **95** | Not modelled yet |
| **Total joined `hail-2/record` suite** | **111** | **786** | **`616 + 9 + 66 + 95 = 786`** |

### Listed Modelled Rules (88 Rules — `modelled-rules.toml`)

- **Area 1 — Record reading, signatures, keys, governing chain, self chain (26 rules):**
  `define.landing`, `define.ancestors`, `define.own-reading`, `define.lands-once`,
  `define.later-version`, `define.first-not-judged`, `define.replay-result`,
  `define.signature`, `define.signature-security-key`, `define.key-of-a-block`,
  `define.signs`, `define.proof-of-possession`, `define.governing-state`,
  `define.active-keys`, `define.retirement`, `define.revocation`, `define.falls`,
  `rule.genesis`, `define.record-id`, `define.pin`, `rule.governance`,
  `define.has-cover`, `define.cover-kept`, `define.no-tie`, `rule.self`,
  `define.self-no-tie`.
- **Area 2 — Cover and vouching (9 rules):**
  `define.namespace-of-a-marker`, `define.name-of-a-file`, `define.committer`,
  `define.signer`, `rule.cover`, `define.covered`, `define.vouched`,
  `define.signed-directly`, `define.cover-falls`.
- **Area 3 — Matters (9 rules):**
  `define.matter`, `define.matters-there`, `define.matter-does`, `define.grant-in-force`,
  `define.matter-known`, `define.collaborator-scope`, `define.matter-act-in-force`,
  `define.copy-asks-nothing`, `rule.matter`.
- **Area 3 — Asks, decisions, stops, presence, withdrawal, take-up, owed, claims (33 rules):**
  `define.ask-for-a-decision`, `define.asks-there`, `define.turns`, `define.decider`,
  `define.decision-does`, `define.close-tie`, `define.expires`, `define.expire-may`,
  `define.grant-reach`, `define.holds`, `define.holds-message`, `define.holds-answer`,
  `define.holds-warn`, `define.holds-owner`, `define.holds-brief`, `define.holds-stop`,
  `define.stop-act-in-force`, `define.stop-does`, `define.presence`, `define.withdrawal`,
  `define.ask-teams`, `define.taken-up`, `define.addressees`, `define.owed`,
  `define.owed-closes`, `define.claim`, `rule.decision`, `rule.expire`, `rule.claim`,
  `rule.stop`, `rule.presence`, `rule.withdrawal`, `rule.take-up`.
- **Area 3 — Sessions and usage checkpoints (11 rules):**
  `define.sessions-there`, `define.session-does`, `define.wake`, `define.session-ends-with`,
  `define.usage-may`, `define.usage-does`, `define.usage-adds`, `rule.start`,
  `rule.session`, `rule.forced-end`, `rule.usage`.

### Singly-Named Cross-Area Exceptions of Modelled Rules (9 Cases)

Every case below belongs to one of the 88 listed modelled rules above, but fails in `Oracle.lean`
solely because the test case exercises an unmodelled Area 4 or Area 5 rule. All 9 are verified
by `scripts/run_oracle.py` and tracked in `[exceptions]` of `modelled-rules.toml`:

1. **`first-hail-of-a-record-under-the-folder-of-another-day`** (`rule.genesis`):
   first hail lies under a mismatched date folder; requires unmodelled Area 5 `define.at-its-path`
   (`h-path-mismatch`) before genesis evaluation.
2. **`of-two-files-of-one-commit-the-first-path-holds-the-id-wrong-as-it-is`** (`define.lands-once`):
   first path-ordered file lies under a mismatched date folder; requires unmodelled Area 5
   `define.at-its-path` (`h-path-mismatch`).
3. **`tombstone-that-is-the-second-file-of-its-id`** (`define.lands-once`):
   combines redaction (`h-redacted`) with a later tombstone file at an alternate path; requires
   unmodelled Area 5 `rule.redaction` and `define.tombstone`.
4. **`redaction-signed-in-its-namespace`** (`define.namespace-of-a-marker`):
   tests a `REDACTION` signed in `hail-governance` and its `h-redacted` effect on the target hail;
   `Oracle.lean` enforces the `hail-governance` namespace check but does not model Area 5
   `rule.redaction` / `define.redaction-does`.
5. **`submission-unsigned-where-signing-is-optional`** (`rule.cover`):
   unsigned `REQUEST` pinning a head under optional signing must fail `h-signature-required`;
   requires unmodelled Area 4 `define.pins-a-head`.
6. **`submission-vouched-for`** (`rule.cover`):
   vouched `REQUEST` pinning a head must fail `h-verdict-independence`; requires unmodelled
   Area 4 `define.pins-a-head`.
7. **`merge-claim-vouched-for`** (`rule.cover`):
   vouched `WILCO` naming a `VERDICT` must fail `h-verdict-independence`; requires unmodelled
   Area 4 `define.merge-claim`.
8. **`turns-run-through-a-file-void-by-its-own-reading`** (`define.ancestors`):
   checks `h-merge-claim-spent` after a submission withdrawal two turns earlier; requires
   unmodelled Area 4 `rule.submission` and `rule.merge-claim`.
9. **`verdict-closes-what-its-sender-owes-for-the-submission`** (`define.owed-closes`):
   standing `VERDICT` closes what its sender owes on a submission; requires unmodelled Area 4
   `rule.submission` and `define.verdict-in-force`.

### Rules Not Modelled Yet (23 Rules — 161 Cases)

- **Area 4 — Review and merge in the record (11 rules, 66 cases):**
  `define.pins-a-head`, `define.submission-does`, `define.verdict-on`,
  `define.verdict-in-force`, `define.merge-claim`, `define.merge-claim-fits`,
  `define.merge-claim-open`, `define.names-void`, `rule.submission`, `rule.verdict`,
  `rule.merge-claim`.
- **Area 5 — Redaction and record tree layout (12 rules, 95 cases):**
  `rule.redaction`, `define.redaction-once`, `define.redaction-does`, `define.tombstone`,
  `define.path-of-a-hail`, `define.at-its-path`, `define.merge-in-a-record`,
  `define.never-changes`, `rule.profile`, `define.profile-does`, `define.picture-not-read`,
  `define.pin-head`.

## Proof Provenance: Three Kinds of Theorems & Citation Rules

Every theorem in this package belongs to exactly one of three kinds. Verdicts citing
this package MUST state which kind each cited property belongs to and must never cite
a Kind 3 standalone model proof as a proof about `Oracle.lean` or a downstream build.

| Kind | What It Proves | Exact Groups Covered |
|---|---|---|
| **Kind 1 — Direct-Execution Kernel Functions** | Proved directly on a kernel function that `Oracle.lean` calls (holds of the executable insofar as `Oracle.lean` passes arguments in the right order, pinned by Kind 2 / vectors). | `Kernel1.bytePathLt`, `Kernel1.isIdHolderBool`; `Kernel2.vouchSelect` (`amendment-filers-and-cap` multi-filer vouching); `Kernel3.grantInForce` (via exact equality theorems); `Kernel4.turnBefore`, `Kernel4.clash`, `Kernel4.usageDelta` |
| **Kind 2 — Executable Refinement & End-to-End Witnesses (`OracleRefinement.lean`)** | Proved directly on `Oracle.lean`'s own executable functions (24 refinement theorems) or evaluated end-to-end through `Oracle.replay` in the Lean kernel (8 constructive witnesses). | `computeSpent` <-> `holdsId`/`isDuplicate`, `findStopIdx` <-> `isStopFile`/`BeforeStop`, `judgeGovernance`/`stepGovPass`/`runGovLoop` -> `ValidGovChain` & `kind` constancy, `evalCoverFalls` unsigned immunity, `judgeCover` `VERDICT` direct-only, `coveringKeys` two-filer void & unique-filer soundness, `grantInForce` exact equality & permanent expiry after close, `applyMatterDoes` absent no-op & monotonicity, `isDecUsable` claimed/lapsed false, `fDecisionOpen` terminal-ask false, `closeRival` rival detection on clash, `fStartRoom` exact cap check & fail-closed at cap, plus 8 `Oracle.replay` witnesses (including `projectUsage` cumulative delta & `counter-reset` argument-order witness) |
| **Kind 3 — Standalone Model Proofs (NOT Linked to `Oracle.lean`)** | Proved over abstract Lean models of `rules-1.toml` that `Oracle.lean` neither calls nor has a refinement bridge to yet. Executable conformance for these areas rests on the 616 held golden record vectors (`scripts/run_oracle.py`), not on a refinement proof. | `Kernel1`: `IsParent`, `IsAncestor` DAG acyclicity & prefix stability; `Kernel2`: `inTie`, `standsAgainstHead`, `evalGovCommit`, `findUniquePre`, `fallIter`, `fallStep`, `hasCountingSig`, `SelfPassInv`, `stepSelfPass`, `currentStanding`, `ordinarySurvives`, `CoverRulePasses`; `Kernel3`: `ValidMatterTrace`, `Acyclic`, `ClosedLinks`, `replayMatters`, `applyAction`; `Kernel4`: `thingsClash`, `inTurnTie`, `decisionOpenOk`, `decUsable`, `decCanExpire`, `askLiftsStop`, `BotSessionsInv`, `HoldsExclusive`, `applyStart`/`Claim`/`Release`/`End`/`GovTrim` |

## Modules & Executables

| Target | `rules-1.toml` Scope | Summary |
|---|---|---|
| `HailProofs.Basic` | Shared core types | `HailRef`, `Namespace`, `SigningMode`, `RecordKind`, `OwnReading` |
| `HailProofs.Json` | Pure-`Init` wire codec | Fuel-bounded total JSON parser, canonical key-sorted equality (`Json.beq_refl`), and renderer |
| `HailProofs.Kernel1Landing` | `define.lands-once`, `define.ancestors`, `define.later-version`, `define.first-not-judged` | Kind 1: `bytePathLt`, `isIdHolderBool`; Kind 2-bridged: `holdsId`, `isDuplicate`, `isStopFile`, `BeforeStop`; Kind 3 model: `IsParent`, `IsAncestor` |
| `HailProofs.Kernel2Governance` | `pass.governance`, `rule.governance`, `define.no-tie`, `pass.self`, `define.falls`, `define.cover-falls`, `define.signed-directly`, `define.vouched` (`teams.<team>.filers`) | Kind 1: Part G `vouchSelect` (6 theorems); Kind 2-bridged: `ValidGovChain` monotonicity & `cover-kept`; Kind 3 model: governing ties (`evalGovCommit`), `define.falls` fixed-point & interleaved `pass.self` (`runSelfPass`), cover survival |
| `HailProofs.Kernel3Matters` | `define.matter`, `define.matters-there`, `define.matter-does`, `define.grant-in-force`, `define.matter-no-cycle`, `pass.matters` | Kind 1/2-bridged: `grantInForce`, absent no-op, monotonicity & permanent expiry; Kind 3 model: star-extension DAG acyclicity (`ValidMatterTrace`, `Acyclic`, `ClosedLinks`) |
| `HailProofs.Kernel4AsksAndSessions` | `pass.asks`, `define.turns`, `define.close-tie`, `define.decision-*`, `define.expires`, `define.claim`, `define.stop-does`, `define.session-*`, `define.usage-adds` | Kind 1: `turnBefore`, `CloseThing`/`clash`, `usageDelta`; Kind 3 model: `inTurnTie`, `decisionOpenOk`/`decUsable`/`askLiftsStop`, `BotSessionsInv`/`HoldsExclusive`/`apply*` |
| `HailProofs.Oracle` + `hail-oracle` | Areas 1, 2, 3 & `amendment-filers-and-cap` (88 rules in `modelled-rules.toml`) | Compiled pure Lean 4 executable replay engine covering Pass 0–5, pure RFC 3339 timestamp comparison, and `holds` evaluation (`616/786` joined record cases held; 9 singly-named cross-area exceptions; 23 Area 4–5 rules not modelled yet) |
| `HailProofs.OracleRefinement` | Kind 2 executable bridge & witnesses | 24 executable refinement theorems on `Oracle.lean` functions + 8 kernel-checked constructive `Oracle.replay` witnesses |

## Building, Auditing & Running Against Record Vectors

```bash
lake build
.lake/build/bin/hail-oracle --self-test
python3 -I scripts/check_audit.py
```

To verify the compiled Lean 4 `hail-oracle` binary directly against the `modelled-rules.toml`
manifest on `shoalmark/hail-vectors` (using only single-hail parsing `hailspec.body` and
Ed25519 SSHSIG verification `hailspec.sig` — never importing `hailspec.record`):

```bash
python3 -I -B scripts/run_oracle.py \
  --spec /path/to/hail/spec \
  --vectors /path/to/hail-vectors/hail-2 \
  --rules-manifest modelled-rules.toml
```

`scripts/check_audit.py` enforces zero `sorry`, `sorryAx`, `admit`, `native_decide`,
`unsafe`, `@[implemented_by]`, or custom `axiom` declarations across every `.lean` file,
enforces that **every** public `theorem` under `HailProofs/*.lean` is listed in `Audit.lean`,
runs `lake env lean Audit.lean`, and verifies that all 150 public theorems depend only on
Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

## License

Dual-licensed under `Apache-2.0 OR MIT`, at your option: [LICENSE-APACHE](LICENSE-APACHE),
[LICENSE-MIT](LICENSE-MIT), and [NOTICE](NOTICE).
