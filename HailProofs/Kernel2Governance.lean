import HailProofs.Basic

/-!
# Kernel 2: Governing Chain, Ties, Revocation Propagation, Cover-Fall, and Multi-Filer Vouching

Formalizes and proves the universal invariants of Stage 3 Areas 1 & 2 and
`amendment-filers-and-cap` (`rules-1.toml`):
- `pass.governance`, `rule.governance`, `define.record-fixed`, `define.tables-kept`,
  `define.revoked-once`, `define.root-not-revoked`, `define.cover-kept`, `define.no-tie`
- `define.revocation`, `define.falls`, `pass.self`
- `define.covered`, `define.vouched` (`teams.<team>.filers`), `define.signed-directly`, `define.cover-falls`

## Proof Provenance
- **Kind 1 (direct-execution in `Oracle.lean`):** Part G `vouchSelect` / `vouchHits`
  (called directly by `Oracle.coveringKeys`).
- **Kind 2 (bridged to `Oracle.lean` in `OracleRefinement.lean`):** Part A `ValidGovChain` /
  `ValidGovStep` (`oracle_runGovLoop_validChain`), plus `oracle_unsigned_never_falls`,
  `oracle_verdict_never_vouched`, and `oracle_vouch_*`.
- **Kind 3 (standalone model proofs — NOT proven linked to `Oracle.lean`):** Part B/E
  governing-tie model (`inTie`, `standsAgainstHead`, `evalGovCommit`, `findUniquePre`),
  Part C/F `define.falls` & interleaved `pass.self` model (`fallIter`, `fallStep`,
  `hasCountingSig`, `SelfPassInv`, `stepSelfPass`, `currentStanding`), and Part D cover
  model (`ordinarySurvives`, `CoverRulePasses`). Executable conformance of `Oracle.lean`'s
  own `findGovRival`, `computeFalls`, `runSelfPass`, and `evalCoverFalls` rests on the 616
  held record vectors (`modelled-rules.toml`, out of 786).

All proofs use pure Lean 4 `Init` only (zero `sorry`, zero extra axioms).
-/

namespace HailProofs.Kernel2

-- ============================================================================
-- Part A: Governing Chain Monotonicity & Same-Commit Tie Non-Interference
-- ============================================================================

/-- A revocation entry in a governing body (`define.revocation`, `define.revoked-once`). -/
structure RevokedEntry where
  entryName : String
  keyId : KeyId
  cuts : List HailRef
  deriving DecidableEq, Repr, BEq

/-- Abstract governing body state captured by a standing `GOVERNANCE` hail. -/
structure GovState where
  ref : HailRef
  kind : RecordKind
  signing : SigningMode
  rootKeys : List KeyId
  retiredPeople : List Address
  retiredIdentities : List String
  retiredKeys : List (String × KeyId)
  revokedKeys : List RevokedEntry
  presentSenders : List Address
  /-- Senders that satisfy `define.has-cover` in this governing state. -/
  coveredSenders : List Address
  deriving DecidableEq, Repr

/-- `define.has-cover`: whether `s` has cover in governing state `st`. -/
def HasCover (st : GovState) (s : Address) : Prop :=
  st.rootKeys ≠ [] ∧ s ∈ st.coveredSenders

/-- `define.record-fixed` (`rules-1.toml` line 2663). -/
def RecordFixed (head next : GovState) : Prop :=
  next.kind = head.kind ∧
  (head.signing = SigningMode.enforced → next.signing = SigningMode.enforced) ∧
  (head.rootKeys ≠ [] → next.rootKeys ≠ [])

/-- `define.tables-kept` (`rules-1.toml` line 2684). -/
def TablesKept (head next : GovState) : Prop :=
  (∀ p ∈ head.retiredPeople, p ∈ next.retiredPeople) ∧
  (∀ id ∈ head.retiredIdentities, id ∈ next.retiredIdentities) ∧
  (∀ rk ∈ head.retiredKeys, rk ∈ next.retiredKeys) ∧
  (∀ rv ∈ head.revokedKeys, rv ∈ next.revokedKeys)

/-- `define.revoked-once` (`rules-1.toml` line 2689). -/
def RevokedOnce (head next : GovState) : Prop :=
  ∀ e ∈ next.revokedKeys, e ∉ head.revokedKeys →
    ∀ e' ∈ head.revokedKeys, e'.keyId ≠ e.keyId

/-- `define.root-not-revoked` (`rules-1.toml` line 2713): no key that is or was a root key is revoked. -/
def RootNotRevoked (history : List GovState) (next : GovState) : Prop :=
  ∀ st ∈ (next :: history), ∀ rk ∈ st.rootKeys, ∀ rv ∈ next.revokedKeys, rv.keyId ≠ rk

/-- `define.cover-kept` (`rules-1.toml` line 2707): under optional signing, prior cover is preserved. -/
def CoverKept (history : List GovState) (next : GovState) : Prop :=
  next.signing = SigningMode.optional →
  ∀ s ∈ next.presentSenders,
    (∃ st ∈ history, HasCover st s) → HasCover next s

/--
One valid governance step (`rule.governance`), recording the invariants that hold
whenever `next` is accepted onto a non-empty standing chain `history` whose head is `head`.
-/
structure ValidGovStep (history : List GovState) (head next : GovState) : Prop where
  headInHistory : head ∈ history
  recordFixed : RecordFixed head next
  tablesKept : TablesKept head next
  revokedOnce : RevokedOnce head next
  rootNotRevoked : RootNotRevoked history next
  coverKept : CoverKept history next

/--
A valid governing chain (stored newest-first: `[head, ..., genesis]`),
built from a standing genesis state (`rule.genesis`) by zero or more `ValidGovStep`s.
-/
inductive ValidGovChain : List GovState → Prop where
  | genesis (g : GovState)
      (hroot : ∀ rk ∈ g.rootKeys, ∀ rv ∈ g.revokedKeys, rv.keyId ≠ rk)
      (huniq : ∀ e₁ ∈ g.revokedKeys, ∀ e₂ ∈ g.revokedKeys, e₁.keyId = e₂.keyId → e₁ = e₂) :
      ValidGovChain [g]
  | step {head : GovState} {rest : List GovState} (next : GovState)
      (hchain : ValidGovChain (head :: rest))
      (hstep : ValidGovStep (head :: rest) head next) :
      ValidGovChain (next :: head :: rest)

/--
Theorem 1 (`define.record-fixed` invariant across entire chain):
Every standing governing state in a valid chain has the same `RecordKind` as genesis,
and both `signing = enforced` and `rootKeys ≠ []` are strictly monotone (once set, never undone).
-/
theorem govChain_kind_eq_head :
    ∀ {chain : List GovState}, ValidGovChain chain →
      ∀ st₁ ∈ chain, ∀ st₂ ∈ chain, st₁.kind = st₂.kind := by
  intro chain hchain
  induction hchain with
  | genesis g _ _ =>
    intro st₁ h₁ st₂ h₂
    simp only [List.mem_singleton] at h₁ h₂
    rw [h₁, h₂]
  | @step head rest next _ hstep ih =>
    intro st₁ h₁ st₂ h₂
    have hnk : next.kind = head.kind := hstep.recordFixed.1
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exact hnk.trans (ih head List.mem_cons_self st₂ h₂')
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact (ih st₁ h₁' head List.mem_cons_self).trans hnk.symm
      · exact ih st₁ h₁' st₂ h₂'

theorem govChain_enforced_monotone :
    ∀ {head : GovState} {rest : List GovState}, ValidGovChain (head :: rest) →
      (∃ st ∈ (head :: rest), st.signing = SigningMode.enforced) →
      head.signing = SigningMode.enforced := by
  intro head rest hchain
  generalize hdef : head :: rest = chain at hchain
  induction hchain generalizing head rest with
  | genesis g _ _ =>
    injection hdef with h1 h2
    subst h1; subst h2
    rintro ⟨st, hmem, henf⟩
    simp only [List.mem_singleton] at hmem
    rw [← hmem]; exact henf
  | @step prev prevRest next hprev hstep ih =>
    injection hdef with h1 h2
    subst h1; subst h2
    rintro ⟨st, hmem, henf⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact henf
    · exact hstep.recordFixed.2.1 (ih rfl ⟨st, hmem', henf⟩)

theorem govChain_rootKeys_monotone :
    ∀ {head : GovState} {rest : List GovState}, ValidGovChain (head :: rest) →
      (∃ st ∈ (head :: rest), st.rootKeys ≠ []) →
      head.rootKeys ≠ [] := by
  intro head rest hchain
  generalize hdef : head :: rest = chain at hchain
  induction hchain generalizing head rest with
  | genesis g _ _ =>
    injection hdef with h1 h2
    subst h1; subst h2
    rintro ⟨st, hmem, hrk⟩
    simp only [List.mem_singleton] at hmem
    rw [← hmem]; exact hrk
  | @step prev prevRest next hprev hstep ih =>
    injection hdef with h1 h2
    subst h1; subst h2
    rintro ⟨st, hmem, hrk⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hrk
    · exact hstep.recordFixed.2.2 (ih rfl ⟨st, hmem', hrk⟩)

/--
Theorem 2 (`define.tables-kept` global monotonicity):
Every entry in `revokedKeys` (and retired tables) of ANY earlier standing governing state
remains present verbatim in the head of the chain.
-/
theorem govChain_revoked_preserved :
    ∀ {head : GovState} {rest : List GovState}, ValidGovChain (head :: rest) →
      ∀ st ∈ (head :: rest), ∀ rv ∈ st.revokedKeys, rv ∈ head.revokedKeys := by
  intro head rest hchain
  generalize hdef : head :: rest = chain at hchain
  induction hchain generalizing head rest with
  | genesis g _ _ =>
    injection hdef with h1 h2
    subst h1; subst h2
    intro st hmem rv hrv
    simp only [List.mem_singleton] at hmem
    rw [hmem] at hrv
    exact hrv
  | @step prev prevRest next _ hstep ih =>
    injection hdef with h1 h2
    subst h1; subst h2
    intro st hmem rv hrv
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hrv
    · exact hstep.tablesKept.2.2.2 rv (ih rfl st hmem' rv hrv)

/--
Theorem 3 (`define.root-not-revoked` global safety):
No key that is or was EVER a root key in ANY standing governing state of the chain
appears in `revokedKeys` of the head (or of any standing state).
-/
theorem govChain_no_root_revoked :
    ∀ {head : GovState} {rest : List GovState}, ValidGovChain (head :: rest) →
      ∀ st ∈ (head :: rest), ∀ rk ∈ st.rootKeys, ∀ rv ∈ head.revokedKeys, rv.keyId ≠ rk := by
  intro head rest hchain
  generalize hdef : head :: rest = chain at hchain
  induction hchain generalizing head rest with
  | genesis g hroot _ =>
    injection hdef with h1 h2
    subst h1; subst h2
    intro st hmem rk hrk rv hrv
    simp only [List.mem_singleton] at hmem
    rw [hmem] at hrk
    exact hroot rk hrk rv hrv
  | @step prev prevRest next _ hstep _ =>
    injection hdef with h1 h2
    subst h1; subst h2
    intro st hmem rk hrk rv hrv
    exact hstep.rootNotRevoked st hmem rk hrk rv hrv

/--
Theorem 4 (`define.revoked-once` immutability of revocation cuts):
Once a key `k` appears in `revokedKeys` at any earlier standing state with entry `e₁`,
no later standing state can add a different revocation entry for `k` — its cuts are fixed for good.
-/
theorem govChain_revoked_cut_unique :
    ∀ {head : GovState} {rest : List GovState}, ValidGovChain (head :: rest) →
      ∀ st ∈ (head :: rest), ∀ e₁ ∈ st.revokedKeys, ∀ e₂ ∈ head.revokedKeys,
        e₁.keyId = e₂.keyId → e₂ ∈ st.revokedKeys ∨ e₁ = e₂ := by
  intro head rest hchain
  generalize hdef : head :: rest = chain at hchain
  induction hchain generalizing head rest with
  | genesis g _ huniq =>
    injection hdef with h1 h2
    subst h1; subst h2
    intro st hmem e₁ he₁ e₂ he₂ hkid
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact Or.inl he₂
  | @step prev prevRest next _ hstep ih =>
    injection hdef with h1 h2
    subst h1; subst h2
    intro st hmem e₁ he₁ e₂ he₂ hkid
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact Or.inl he₂
    · by_cases he₂_prev : e₂ ∈ prev.revokedKeys
      · exact ih rfl st hmem' e₁ he₁ e₂ he₂_prev hkid
      · have he₁_prev : e₁ ∈ prev.revokedKeys := govChain_revoked_preserved ‹ValidGovChain (prev :: prevRest)› st hmem' e₁ he₁
        have hne := hstep.revokedOnce e₂ he₂ he₂_prev e₁ he₁_prev
        exact absurd hkid hne

/--
Theorem 5 (`define.cover-kept` permanent cover):
In any valid chain whose head has `signing = optional`, any sender present at the head
that EVER had cover in any earlier standing governing state STILL has cover at the head.
-/
theorem govChain_cover_never_dropped :
    ∀ {head : GovState} {rest : List GovState}, ValidGovChain (head :: rest) →
      head.signing = SigningMode.optional →
      ∀ s ∈ head.presentSenders,
        (∃ st ∈ (head :: rest), HasCover st s) → HasCover head s := by
  intro head rest hchain hopt s hs hex
  generalize hdef : head :: rest = chain at hchain
  cases hchain with
  | genesis g _ _ =>
    injection hdef with h1 h2
    subst h1; subst h2
    rcases hex with ⟨st, hmem, hcov⟩
    simp only [List.mem_singleton] at hmem
    rw [hmem] at hcov
    exact hcov
  | @step prev prevRest next _ hstep =>
    injection hdef with h1 h2
    subst h1; subst h2
    rcases hex with ⟨st, hmem, hcov⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hcov
    · exact hstep.coverKept hopt s hs ⟨st, hmem', hcov⟩

-- ============================================================================
-- Part B: `define.no-tie` — Symmetry & Void-at-Landing Non-Interference (M1/N1)
-- ============================================================================

/--
Abstract candidate hail in one commit evaluated against a fixed base head `H`
(`define.no-tie` and `define.self-no-tie`).
- `preTieOk H c`: holds every fact before `no-tie` against base `H`.
- `postTieOk H c`: holds every fact after `no-tie` against base `H`.
-/
structure CommitCandidate where
  uid : Nat
  preTieOk : Bool
  postTieOk : Bool
  deriving DecidableEq, Repr

/-- Number of candidates in a commit batch that pass all facts before `no-tie` against the same head. -/
def preTieCount (batch : List CommitCandidate) : Nat :=
  (batch.filter fun c => c.preTieOk).length

/--
Whether candidate `c` in `batch` is in a same-head tie (`define.no-tie` / `define.self-no-tie`):
`c` passes all pre-tie facts, AND another distinct candidate in `batch` also passes all pre-tie facts.
-/
def inTie (batch : List CommitCandidate) (c : CommitCandidate) : Prop :=
  c ∈ batch ∧ c.preTieOk = true ∧
  ∃ c' ∈ batch, c' ≠ c ∧ c'.preTieOk = true

/--
Whether candidate `c` stands against this base head:
it passes pre-tie, is in no tie, and passes post-tie.
-/
def standsAgainstHead (batch : List CommitCandidate) (c : CommitCandidate) : Prop :=
  c ∈ batch ∧ c.preTieOk = true ∧ ¬ inTie batch c ∧ c.postTieOk = true

/--
Theorem 6 (`define.no-tie` symmetry & mutual exclusion):
If two distinct candidates in one commit both pass all pre-tie facts against the same head,
they tie and NEITHER stands — regardless of their order in the commit.
-/
theorem tie_symmetric_neither_stands {batch : List CommitCandidate}
    {c₁ c₂ : CommitCandidate} (h₁ : c₁ ∈ batch) (h₂ : c₂ ∈ batch)
    (hne : c₁ ≠ c₂) (hp₁ : c₁.preTieOk = true) (hp₂ : c₂.preTieOk = true) :
    inTie batch c₁ ∧ inTie batch c₂ ∧
    ¬ standsAgainstHead batch c₁ ∧ ¬ standsAgainstHead batch c₂ := by
  have ht₁ : inTie batch c₁ := ⟨h₁, hp₁, c₂, h₂, hne.symm, hp₂⟩
  have ht₂ : inTie batch c₂ := ⟨h₂, hp₂, c₁, h₁, hne, hp₁⟩
  exact ⟨ht₁, ht₂, fun hs => hs.2.2.1 ht₁, fun hs => hs.2.2.1 ht₂⟩

/--
Theorem 7 (`define.no-tie` uniqueness of winner):
Against a given head in one commit, at most ONE candidate can stand.
-/
theorem standsAgainstHead_unique {batch : List CommitCandidate}
    {c₁ c₂ : CommitCandidate}
    (hs₁ : standsAgainstHead batch c₁) (hs₂ : standsAgainstHead batch c₂) :
    c₁ = c₂ := by
  by_cases heq : c₁ = c₂
  · exact heq
  · exfalso
    exact hs₁.2.2.1 ⟨hs₁.1, hs₁.2.1, c₂, hs₂.1, Ne.symm heq, hs₂.2.1⟩

/--
Theorem 8 (`define.no-tie` order-invariance):
Reordering candidates in a commit (same membership set) never changes who ties or who stands.
-/
theorem standsAgainstHead_mem_equiv {b₁ b₂ : List CommitCandidate}
    (heq : ∀ x, x ∈ b₁ ↔ x ∈ b₂) (c : CommitCandidate) :
    standsAgainstHead b₁ c ↔ standsAgainstHead b₂ c := by
  have htie : inTie b₁ c ↔ inTie b₂ c := by
    constructor
    · rintro ⟨hc, hp, c', hc', hne, hp'⟩
      exact ⟨(heq c).mp hc, hp, c', (heq c').mp hc', hne, hp'⟩
    · rintro ⟨hc, hp, c', hc', hne, hp'⟩
      exact ⟨(heq c).mpr hc, hp, c', (heq c').mpr hc', hne, hp'⟩
  constructor
  · rintro ⟨hc, hp, hnt, hpost⟩
    exact ⟨(heq c).mp hc, hp, fun ht => hnt (htie.mpr ht), hpost⟩
  · rintro ⟨hc, hp, hnt, hpost⟩
    exact ⟨(heq c).mpr hc, hp, fun ht => hnt (htie.mp ht), hpost⟩

/--
Theorem 9 (`define.no-tie` void-at-landing non-interference — the M1 / N1 theorem):
Adding or removing a candidate `bad` that fails its pre-tie facts (`bad.preTieOk = false`)
NEVER creates a tie, NEVER breaks a tie, and NEVER changes whether any other candidate stands.
-/
theorem void_preTie_noninterference {batch : List CommitCandidate}
    {bad c : CommitCandidate} (hbad : bad.preTieOk = false) (hne : c ≠ bad) :
    standsAgainstHead (bad :: batch) c ↔ standsAgainstHead batch c := by
  have htie : inTie (bad :: batch) c ↔ inTie batch c := by
    constructor
    · rintro ⟨hc, hp, c', hc', hnec', hp'⟩
      have hc_in : c ∈ batch := by
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact absurd rfl hne
        · exact hrest
      have hc'_in : c' ∈ batch := by
        rcases List.mem_cons.mp hc' with rfl | hrest
        · rw [hbad] at hp'; exact Bool.noConfusion hp'
        · exact hrest
      exact ⟨hc_in, hp, c', hc'_in, hnec', hp'⟩
    · rintro ⟨hc, hp, c', hc', hnec', hp'⟩
      exact ⟨List.mem_cons_of_mem _ hc, hp, c', List.mem_cons_of_mem _ hc', hnec', hp'⟩
  constructor
  · rintro ⟨hc, hp, hnt, hpost⟩
    have hc_in : c ∈ batch := by
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact absurd rfl hne
      · exact hrest
    exact ⟨hc_in, hp, fun ht => hnt (htie.mpr ht), hpost⟩
  · rintro ⟨hc, hp, hnt, hpost⟩
    exact ⟨List.mem_cons_of_mem _ hc, hp, fun ht => hnt (htie.mp ht), hpost⟩

-- ============================================================================
-- Part C: Revocation Propagation, `define.falls`, and No-Resurrection
-- ============================================================================

/--
Abstract revocation set over a record (`define.revocation`):
`revokedAt k idx = true` means a standing governing hail landing AFTER index `idx`
revoked key `k` and NO cut of that key's revocation entries keeps hail `idx`.
-/
structure RevocationEnv where
  revokedAt : KeyId → Nat → Bool

/-- `r₁ ≤ r₂`: `r₂` revokes at least everything `r₁` revokes (monotone growth as commits land). -/
def RevLe (r₁ r₂ : RevocationEnv) : Prop :=
  ∀ k idx, r₁.revokedAt k idx = true → r₂.revokedAt k idx = true

/--
A `SELF-GOVERNANCE` hail in a record of `n` hails (indexed `0 .. n-1`).
- `stoodAtLanding`: whether `rule.self` let it stand where it landed.
- `supersedes`: optional index of the sender's prior standing `SELF-GOVERNANCE` hail (`< idx`).
- `countingSigs`: keys whose signatures counted where this hail landed.
-/
structure SelfHail where
  idx : Nat
  sender : Address
  stoodAtLanding : Bool
  supersedes : Option Nat
  countingSigs : List KeyId
  deriving DecidableEq, Repr

/-- Well-formedness: every `supersedes` points to a strictly earlier index (DAG property). -/
def SelfRecordWf (n : Nat) (hails : Nat → SelfHail) : Prop :=
  ∀ i, i < n →
    (hails i).idx = i ∧
    ∀ p, (hails i).supersedes = some p → p < i

/--
True iff hail `i` still has at least one signature from landing that is NOT revoked
under `rev` (`define.revocation` + `define.falls`).
-/
def hasCountingSig (rev : RevocationEnv) (h : SelfHail) : Bool :=
  h.countingSigs.any fun k => !rev.revokedAt k h.idx

/--
One step of `define.falls`:
Given current survival map `alive : Nat → Bool`, hail `i` remains alive iff:
1. It stood where it landed (`stoodAtLanding = true`),
2. It still has at least one counting signature under `rev`, and
3. If it names `supersedes = some p`, then `p` is also alive.
-/
def fallStep (rev : RevocationEnv) (hails : Nat → SelfHail) (alive : Nat → Bool) (i : Nat) : Bool :=
  let h := hails i
  h.stoodAtLanding &&
  hasCountingSig rev h &&
  match h.supersedes with
  | none => true
  | some p => alive p

/-- `k`-step iteration of `fallStep`, starting from `stoodAtLanding`. -/
def fallIter (rev : RevocationEnv) (hails : Nat → SelfHail) : Nat → (Nat → Bool)
  | 0 => fun i => (hails i).stoodAtLanding
  | k + 1 => fallStep rev hails (fallIter rev hails k)

/-- Helper: `hasCountingSig` is antitone in `rev` (more revocations ⇒ fewer counting sigs). -/
theorem hasCountingSig_antitone {r₁ r₂ : RevocationEnv} (hle : RevLe r₁ r₂) (h : SelfHail) :
    hasCountingSig r₂ h = true → hasCountingSig r₁ h = true := by
  simp only [hasCountingSig, List.any_eq_true, Bool.not_eq_true']
  rintro ⟨k, hk, hnotrev₂⟩
  refine ⟨k, hk, ?_⟩
  cases hrev₁ : r₁.revokedAt k h.idx with
  | false => rfl
  | true =>
    have := hle k h.idx hrev₁
    rw [hnotrev₂] at this
    exact Bool.noConfusion this

/-- Helper: `fallStep` is monotone in `alive`. -/
theorem fallStep_mono_alive (rev : RevocationEnv) (hails : Nat → SelfHail)
    {a₁ a₂ : Nat → Bool} (hle : ∀ j, a₁ j = true → a₂ j = true) (i : Nat) :
    fallStep rev hails a₁ i = true → fallStep rev hails a₂ i = true := by
  simp only [fallStep, Bool.and_eq_true]
  rintro ⟨⟨hstood, hsig⟩, hsup⟩
  refine ⟨⟨hstood, hsig⟩, ?_⟩
  cases hsp : (hails i).supersedes with
  | none => rfl
  | some p =>
    simp only [hsp] at hsup
    exact hle p hsup

/-- Helper: `fallStep` is antitone in `rev`. -/
theorem fallStep_antitone_rev {r₁ r₂ : RevocationEnv} (hle : RevLe r₁ r₂)
    (hails : Nat → SelfHail) {a₁ a₂ : Nat → Bool}
    (ha : ∀ j, a₂ j = true → a₁ j = true) (i : Nat) :
    fallStep r₂ hails a₂ i = true → fallStep r₁ hails a₁ i = true := by
  simp only [fallStep, Bool.and_eq_true]
  rintro ⟨⟨hstood, hsig⟩, hsup⟩
  refine ⟨⟨hstood, hasCountingSig_antitone hle _ hsig⟩, ?_⟩
  cases hsp : (hails i).supersedes with
  | none => rfl
  | some p =>
    simp only [hsp] at hsup
    exact ha p hsup

/--
Theorem 10 (`define.falls` "void at landing stays void" — No Resurrection I):
If a `SELF-GOVERNANCE` hail was void where it landed (`stoodAtLanding = false`),
then at EVERY iteration `k` and under EVERY revocation environment, it stays void (`false`).
-/
theorem void_at_landing_never_resurrects (rev : RevocationEnv) (hails : Nat → SelfHail)
    (k i : Nat) (hvoid : (hails i).stoodAtLanding = false) :
    fallIter rev hails k i = false := by
  cases k with
  | zero => exact hvoid
  | succ k' => simp [fallIter, fallStep, hvoid]

/--
Theorem 11 (`define.falls` step-wise shrinkage — fallen hails never resurrect within replay):
`fallIter` is monotonically non-increasing in `k`: once `false`, always `false`.
-/
theorem fallIter_antitone_step (rev : RevocationEnv) (hails : Nat → SelfHail) :
    ∀ k i, fallIter rev hails (k + 1) i = true → fallIter rev hails k i = true := by
  intro k
  induction k with
  | zero =>
    intro i h
    simp only [fallIter, fallStep, Bool.and_eq_true] at h
    exact h.1.1
  | succ k' ih =>
    intro i h
    exact fallStep_mono_alive rev hails ih i h

/--
Theorem 12 (`define.falls` — No Resurrection II under growing revocations):
If more revocations land later (`RevLe r₁ r₂`), every `SELF-GOVERNANCE` hail that
fell under `r₁` STILL falls under `r₂` — a later revocation never brings a fallen hail back!
-/
theorem fallen_never_resurrects_under_more_revocations
    {r₁ r₂ : RevocationEnv} (hle : RevLe r₁ r₂) (hails : Nat → SelfHail) :
    ∀ k i, fallIter r₂ hails k i = true → fallIter r₁ hails k i = true := by
  intro k
  induction k with
  | zero => intro i h; exact h
  | succ k' ih =>
    intro i h
    exact fallStep_antitone_rev hle hails ih i h

/--
Theorem 13 (`define.falls` finite termination & exact fixed point):
For a well-formed record of `n` hails (`supersedes` points to `< i`),
index `i < n` stabilizes by step `i + 1` (and therefore the ENTIRE record stabilizes at step `n`!).
-/
theorem fallIter_stabilizes_at_index (rev : RevocationEnv) (hails : Nat → SelfHail)
    {n : Nat} (hwf : SelfRecordWf n hails) :
    ∀ i, i < n → ∀ k, i + 1 ≤ k →
      fallIter rev hails (k + 1) i = fallIter rev hails k i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi k hk
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero i)
    | succ k' =>
      have hk'_ge : i ≤ k' := Nat.le_of_succ_le_succ hk
      change fallStep rev hails (fallIter rev hails (k' + 1)) i =
             fallStep rev hails (fallIter rev hails k') i
      simp only [fallStep]
      cases hsp : (hails i).supersedes with
      | none => rfl
      | some p =>
        have hp_lt_i : p < i := (hwf i hi).2 p hsp
        have hp_lt_n : p < n := Nat.lt_trans hp_lt_i hi
        have hp_le_k' : p + 1 ≤ k' := Nat.le_trans hp_lt_i hk'_ge
        have heq := ih p hp_lt_i hp_lt_n k' hp_le_k'
        dsimp only
        rw [heq]

/--
Corollary 13b (Global fixed point at step `n`):
`fallIter rev hails n` is an exact fixed point of `fallStep` on all `i < n`,
and every surviving hail satisfies all three `define.falls` conditions.
-/
theorem fallIter_fixed_point (rev : RevocationEnv) (hails : Nat → SelfHail)
    {n : Nat} (hwf : SelfRecordWf n hails) :
    ∀ i, i < n →
      fallStep rev hails (fallIter rev hails n) i = fallIter rev hails n i := by
  intro i hi
  exact fallIter_stabilizes_at_index rev hails hwf i hi n hi

theorem surviving_self_sound (rev : RevocationEnv) (hails : Nat → SelfHail)
    {n : Nat} (hwf : SelfRecordWf n hails) {i : Nat} (hi : i < n)
    (hsurv : fallIter rev hails n i = true) :
    (hails i).stoodAtLanding = true ∧
    hasCountingSig rev (hails i) = true ∧
    ∀ p, (hails i).supersedes = some p → fallIter rev hails n p = true := by
  have hfp := fallIter_fixed_point rev hails hwf i hi
  rw [← hfp] at hsurv
  simp only [fallStep, Bool.and_eq_true] at hsurv
  refine ⟨hsurv.1.1, hsurv.1.2, ?_⟩
  intro p hp
  have h2 := hsurv.2
  simp only [hp] at h2
  exact h2

-- ============================================================================
-- Part D: `define.covered`, `define.signed-directly`, and `define.cover-falls`
-- ============================================================================

/-- How a standing ordinary hail (`pass.hails`) was covered at landing (`define.covered`). -/
inductive LandingCover where
  | voidAtLanding
  | unsigned
  | signedOrVouched (sigs : List (KeyId × Option Nat))
    -- Each `(k, none)` is a governing key (root / first / bot signing key);
    -- each `(k, some sgIdx)` is a person's own key granted by standing SELF-GOVERNANCE hail `sgIdx`.
  deriving DecidableEq, Repr

/--
Whether one counting signature `(k, src)` from landing still counts under `rev`
and surviving `SELF-GOVERNANCE` map `selfAlive` (`define.cover-falls`).
-/
def sigStillCounts (rev : RevocationEnv) (selfAlive : Nat → Bool) (hailIdx : Nat)
    (sig : KeyId × Option Nat) : Bool :=
  let (k, src) := sig
  !rev.revokedAt k hailIdx &&
  match src with
  | none => true
  | some sgIdx => selfAlive sgIdx

/-- Whether an ordinary hail at `hailIdx` survives after falls (`define.cover-falls`). -/
def ordinarySurvives (rev : RevocationEnv) (selfAlive : Nat → Bool) (hailIdx : Nat)
    (cover : LandingCover) : Bool :=
  match cover with
  | LandingCover.voidAtLanding => false
  | LandingCover.unsigned => true
  | LandingCover.signedOrVouched sigs => sigs.any (sigStillCounts rev selfAlive hailIdx)

/--
Theorem 14 (`define.cover-falls` unsigned immunity):
A hail that stood unsigned NEVER falls under any revocations or `SELF-GOVERNANCE` falls.
-/
theorem unsigned_never_falls (rev : RevocationEnv) (selfAlive : Nat → Bool) (idx : Nat) :
    ordinarySurvives rev selfAlive idx LandingCover.unsigned = true := rfl

/--
Theorem 15 (`define.cover-falls` void permanence):
An ordinary hail that was void at landing NEVER becomes standing under any revocations or falls.
-/
theorem ordinary_void_never_resurrects (rev : RevocationEnv) (selfAlive : Nat → Bool) (idx : Nat) :
    ordinarySurvives rev selfAlive idx LandingCover.voidAtLanding = false := rfl

/--
Theorem 16 (`define.cover-falls` monotonicity under growing revocations):
As more revocations land (`RevLe r₁ r₂`), an ordinary hail that fell under `r₁` NEVER
comes back under `r₂`.
-/
theorem ordinary_fallen_never_resurrects
    {r₁ r₂ : RevocationEnv} (hle : RevLe r₁ r₂)
    (hails : Nat → SelfHail) (n idx : Nat) (cover : LandingCover) :
    ordinarySurvives r₂ (fallIter r₂ hails n) idx cover = true →
    ordinarySurvives r₁ (fallIter r₁ hails n) idx cover = true := by
  cases cover with
  | voidAtLanding => intro h; exact h
  | unsigned => intro _; rfl
  | signedOrVouched sigs =>
    simp only [ordinarySurvives, List.any_eq_true, sigStillCounts, Bool.and_eq_true, Bool.not_eq_true']
    rintro ⟨⟨k, src⟩, hmem, hnotrev₂, hsrc₂⟩
    refine ⟨⟨k, src⟩, hmem, ?_, ?_⟩
    · cases hrev₁ : r₁.revokedAt k idx with
      | false => rfl
      | true =>
        have := hle k idx hrev₁
        rw [hnotrev₂] at this
        exact Bool.noConfusion this
    · cases src with
      | none => rfl
      | some sgIdx =>
        exact fallen_never_resurrects_under_more_revocations hle hails n sgIdx hsrc₂

/--
Theorem 17 (`define.cover-falls` surviving-cover soundness):
Every surviving signed/vouched hail retains at least one signature from landing whose
key is unrevoked (or cut-kept) and, if it is a person's own key, whose granting
`SELF-GOVERNANCE` hail itself still survives.
-/
theorem ordinary_surviving_has_live_backing
    (rev : RevocationEnv) (selfAlive : Nat → Bool) (idx : Nat)
    (sigs : List (KeyId × Option Nat))
    (hsurv : ordinarySurvives rev selfAlive idx (LandingCover.signedOrVouched sigs) = true) :
    ∃ k src, (k, src) ∈ sigs ∧
      rev.revokedAt k idx = false ∧
      (∀ sgIdx, src = some sgIdx → selfAlive sgIdx = true) := by
  simp only [ordinarySurvives, List.any_eq_true, sigStillCounts, Bool.and_eq_true, Bool.not_eq_true'] at hsurv
  rcases hsurv with ⟨⟨k, src⟩, hmem, hnr, hsrc⟩
  refine ⟨k, src, hmem, hnr, ?_⟩
  intro sgIdx hEq
  subst hEq
  exact hsrc

/--
Theorem 18 (`define.signed-directly` — `VERDICT` direct-only guarantee):
Where a hail requires a signature and its marker is in `direct-only`, vouching NEVER suffices.
-/
def CoverRulePasses (needsSig : Bool) (isDirectOnly : Bool)
    (hasDirectSig : Bool) (hasVouchSig : Bool) : Bool :=
  if !needsSig then true
  else if isDirectOnly then hasDirectSig
  else hasDirectSig || hasVouchSig

theorem direct_only_refuses_vouch_only :
    CoverRulePasses true true false true = false := rfl

theorem direct_only_requires_direct_sig (hasDirect hasVouch : Bool) :
    CoverRulePasses true true hasDirect hasVouch = true → hasDirect = true := by
  simp [CoverRulePasses]

-- ============================================================================
-- Part E: Full Multi-Head Within-Commit Governance Loop (`pass.governance` + `define.no-tie`)
-- ============================================================================

/-- Identifier of a governing chain head (`(id, hash)`). -/
abbrev HeadId := HailRef

/--
A `GOVERNANCE` hail inside a single commit (`pass.governance` + `define.no-tie`):
- `preTie h`: holds every fact before `no-tie` against head `h`
  (`names-head`, `record-fixed`, `may-govern`, `root-signed`).
- `postTie h`: holds every fact after `no-tie` against head `h`.
- `nextHead`: the head this hail becomes if it stands.
-/
structure GovCand where
  uid : Nat
  preTie : HeadId → Bool
  postTie : HeadId → Bool
  nextHead : HeadId

/--
Finds the UNIQUE candidate in `batch` satisfying `preTie h`, returning it together
with the suffix strictly after it in landing order.
Returns `none` if 0 candidates pass `preTie h`, OR if 2+ candidates pass `preTie h` (a tie!).
-/
def findUniquePre (h : HeadId) : List GovCand → Option (GovCand × List GovCand)
  | [] => none
  | g :: rest =>
    if g.preTie h then
      if rest.any (fun g' => g'.preTie h) then none
      else some (g, rest)
    else
      findUniquePre h rest

theorem findUniquePre_length_lt {h : HeadId} :
    ∀ {batch : List GovCand} {g : GovCand} {rest : List GovCand},
      findUniquePre h batch = some (g, rest) → rest.length < batch.length := by
  intro batch
  induction batch with
  | nil => intro g rest hEq; simp [findUniquePre] at hEq
  | cons x xs ih =>
    intro g rest hEq
    simp only [findUniquePre] at hEq
    cases hx : x.preTie h with
    | true =>
      simp only [hx, ↓reduceIte] at hEq
      cases hany : xs.any (fun g' => g'.preTie h) with
      | true => simp [hany] at hEq
      | false =>
        simp only [hany, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨_, rfl⟩
        exact Nat.lt_succ_self xs.length
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at hEq
      exact Nat.lt_trans (ih hEq) (Nat.lt_succ_self xs.length)

theorem findUniquePre_spec {h : HeadId} :
    ∀ {batch : List GovCand} {g : GovCand} {rest : List GovCand},
      findUniquePre h batch = some (g, rest) →
      g.preTie h = true ∧
      (∃ pfx, batch = pfx ++ g :: rest ∧
        (∀ x ∈ pfx, x.preTie h = false) ∧
        (∀ x ∈ rest, x.preTie h = false)) := by
  intro batch
  induction batch with
  | nil => intro g rest hEq; simp [findUniquePre] at hEq
  | cons x xs ih =>
    intro g rest hEq
    simp only [findUniquePre] at hEq
    cases hx : x.preTie h with
    | true =>
      simp only [hx, ↓reduceIte] at hEq
      cases hany : xs.any (fun g' => g'.preTie h) with
      | true => simp [hany] at hEq
      | false =>
        simp only [hany, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        refine ⟨hx, [], rfl, (fun _ hm => nomatch hm), ?_⟩
        intro y hy
        cases hyb : y.preTie h with
        | false => rfl
        | true =>
          have : xs.any (fun g' => g'.preTie h) = true := List.any_eq_true.mpr ⟨y, hy, hyb⟩
          rw [hany] at this
          exact Bool.noConfusion this
    | false =>
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at hEq
      rcases ih hEq with ⟨hg, pfx, hxs, hpfx, hrest⟩
      refine ⟨hg, x :: pfx, by simp [hxs], ⟨?_, hrest⟩⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyp
      · exact hx
      · exact hpfx y hyp

/--
Full multi-head within-commit evaluation (`pass.governance` + `define.no-tie`):
Starting at `head`, if there is a UNIQUE contender `g` in `batch` passing `preTie head`,
and `g` also passes `postTie head`, then `g` stands, advances the head to `g.nextHead`,
and evaluation continues on the suffix `rest` landing strictly AFTER `g` in this commit.
If 0 or ≥2 contenders pass `preTie head` (or the unique contender fails `postTie head`),
no further hail in this commit advances the head.
-/
def evalGovCommit (head : HeadId) (batch : List GovCand) : List GovCand × HeadId :=
  match _hfind : findUniquePre head batch with
  | none => ([], head)
  | some (g, rest) =>
    if g.postTie head then
      let (more, finalHead) := evalGovCommit g.nextHead rest
      (g :: more, finalHead)
    else
      ([], head)
termination_by batch.length
decreasing_by
  exact findUniquePre_length_lt _hfind

private theorem evalGovCommit_eq_none {head : HeadId} {batch : List GovCand}
    (hnone : findUniquePre head batch = none) :
    evalGovCommit head batch = ([], head) := by
  rw [evalGovCommit]
  split
  · rfl
  · rename_i _ _ hEq; rw [hnone] at hEq; simp at hEq

private theorem evalGovCommit_eq_some {head : HeadId} {batch : List GovCand}
    {g : GovCand} {rest : List GovCand}
    (hsome : findUniquePre head batch = some (g, rest)) :
    evalGovCommit head batch =
      if g.postTie head then
        let (more, finalHead) := evalGovCommit g.nextHead rest
        (g :: more, finalHead)
      else
        ([], head) := by
  rw [evalGovCommit]
  split
  · rename_i hEq; rw [hsome] at hEq; simp at hEq
  · rename_i g' rest' hEq
    rw [hsome] at hEq
    injection hEq with hp
    injection hp with h1 h2
    subst h1; subst h2
    rfl

/-- Helper: if two candidates in `batch` both satisfy `preTie h`, `findUniquePre h batch = none`. -/
theorem findUniquePre_none_of_two {h : HeadId} :
    ∀ {pfx mid suf : List GovCand} {g₁ g₂ : GovCand},
      g₁.preTie h = true → g₂.preTie h = true →
      findUniquePre h (pfx ++ g₁ :: (mid ++ g₂ :: suf)) = none := by
  intro pfx
  induction pfx with
  | nil =>
    intro mid suf g₁ g₂ h₁ h₂
    have hany : (mid ++ g₂ :: suf).any (fun g' => g'.preTie h) = true :=
      List.any_eq_true.mpr ⟨g₂, List.mem_append_right mid List.mem_cons_self, h₂⟩
    simp [findUniquePre, h₁, hany]
  | cons x xs ih =>
    intro mid suf g₁ g₂ h₁ h₂
    simp only [List.cons_append, findUniquePre]
    cases hx : x.preTie h with
    | true =>
      have hany : (xs ++ g₁ :: (mid ++ g₂ :: suf)).any (fun g' => g'.preTie h) = true :=
        List.any_eq_true.mpr ⟨g₁, List.mem_append_right xs List.mem_cons_self, h₁⟩
      simp [hany]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih h₁ h₂

/--
Theorem 19 (Full Multi-Head Tie Cutoff):
If two hails in one commit both satisfy `preTie head` against the current `head`,
they tie and NOTHING stands at or after `head` in that commit (even if another hail
in between named the first hail's `nextHead`).
-/
theorem evalGovCommit_tie_blocks_all {head : HeadId}
    {pfx mid suf : List GovCand} {g₁ g₂ : GovCand}
    (h₁ : g₁.preTie head = true) (h₂ : g₂.preTie head = true) :
    evalGovCommit head (pfx ++ g₁ :: (mid ++ g₂ :: suf)) = ([], head) :=
  evalGovCommit_eq_none (findUniquePre_none_of_two h₁ h₂)

/-- Helper: inserting a `bad` candidate (`bad.preTie h = false`) preserves `findUniquePre`. -/
private theorem findUniquePre_insert_bad {h : HeadId} {bad : GovCand}
    (hbad : bad.preTie h = false) :
    ∀ (left right : List GovCand),
      (findUniquePre h (left ++ right) = none →
        findUniquePre h (left ++ bad :: right) = none) ∧
      (∀ g rest, findUniquePre h (left ++ right) = some (g, rest) →
        findUniquePre h (left ++ bad :: right) = some (g, rest) ∨
        ∃ r₁ r₂, rest = r₁ ++ r₂ ∧ findUniquePre h (left ++ bad :: right) = some (g, r₁ ++ bad :: r₂)) := by
  intro left
  induction left with
  | nil =>
    intro right
    simp only [List.nil_append, findUniquePre, hbad, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun hn => hn, fun g rest hs => Or.inl hs⟩
  | cons x xs ih =>
    intro right
    simp only [List.cons_append, findUniquePre]
    cases hx : x.preTie h with
    | true =>
      simp only [↓reduceIte]
      have hany_iff : (xs ++ bad :: right).any (fun g' => g'.preTie h) =
                      (xs ++ right).any (fun g' => g'.preTie h) := by
        simp [List.any_append, hbad]
      rw [hany_iff]
      cases hany : (xs ++ right).any (fun g' => g'.preTie h) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨(fun hcontra => nomatch hcontra), fun g rest hs => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        exact Or.inr ⟨xs, right, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih right

/--
Theorem 20 (Full Multi-Head M1/N1 Non-Interference at ANY Position):
Inserting a candidate `bad` that fails `preTie` against every head (`∀ h, bad.preTie h = false`)
at ANY position (`left ++ bad :: right`) in a multi-hail commit produces the EXACT SAME
list of standing governing hails AND the EXACT SAME final head.
-/
theorem evalGovCommit_void_preTie_noninterference
    {bad : GovCand} (hbad : ∀ h, bad.preTie h = false) :
    ∀ (n : Nat) (head : HeadId) (left right : List GovCand),
      (left ++ right).length ≤ n →
      evalGovCommit head (left ++ bad :: right) = evalGovCommit head (left ++ right) := by
  intro n
  induction n with
  | zero =>
    intro head left right hlen
    have hempty : left ++ right = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    rcases List.append_eq_nil_iff.mp hempty with ⟨rfl, rfl⟩
    have hn1 : findUniquePre head [bad] = none := by simp [findUniquePre, hbad head]
    have hn2 : findUniquePre head [] = none := rfl
    rw [List.nil_append, List.nil_append, evalGovCommit_eq_none hn1, evalGovCommit_eq_none hn2]
  | succ n ih =>
    intro head left right hlen
    have hsplit := findUniquePre_insert_bad (hbad head) left right
    cases hfind : findUniquePre head (left ++ right) with
    | none =>
      rw [evalGovCommit_eq_none (hsplit.1 hfind), evalGovCommit_eq_none hfind]
    | some pair =>
      rcases pair with ⟨g, rest⟩
      have hlt : rest.length < (left ++ right).length := findUniquePre_length_lt hfind
      have hrest_le : rest.length ≤ n := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen)
      rcases hsplit.2 g rest hfind with hsame | ⟨r₁, r₂, hrest_eq, hshifted⟩
      · rw [evalGovCommit_eq_some hsame, evalGovCommit_eq_some hfind]
      · rw [evalGovCommit_eq_some hshifted, evalGovCommit_eq_some hfind]
        cases hpost : g.postTie head with
        | false => rfl
        | true =>
          have hsub : evalGovCommit g.nextHead (r₁ ++ bad :: r₂) = evalGovCommit g.nextHead (r₁ ++ r₂) := by
            apply ih g.nextHead r₁ r₂
            rw [← hrest_eq]
            exact hrest_le
          rw [hrest_eq, hsub]

/--
Every standing hail produced by `evalGovCommit head batch` lies in `batch`,
and every step along the chain satisfies `preTie ∧ postTie`.
-/
def ValidCommitChain : HeadId → List GovCand → HeadId → Prop
  | h, [], hFinal => h = hFinal
  | h, g :: more, hFinal =>
    g.preTie h = true ∧ g.postTie h = true ∧ ValidCommitChain g.nextHead more hFinal

/--
Theorem 21 (`pass.governance` multi-head chain soundness within one commit):
The output `(standing, finalHead) = evalGovCommit head batch` forms an unbroken valid
chain from `head` to `finalHead`, and every element of `standing` belongs to `batch`.
-/
theorem evalGovCommit_sound :
    ∀ (n : Nat) (head : HeadId) (batch : List GovCand),
      batch.length ≤ n →
      let res := evalGovCommit head batch
      ValidCommitChain head res.1 res.2 ∧ ∀ g ∈ res.1, g ∈ batch := by
  intro n
  induction n with
  | zero =>
    intro head batch hlen
    have hb : batch = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hb
    rw [evalGovCommit_eq_none rfl]
    exact ⟨rfl, fun _ hm => nomatch hm⟩
  | succ n ih =>
    intro head batch hlen
    cases hfind : findUniquePre head batch with
    | none =>
      rw [evalGovCommit_eq_none hfind]
      exact ⟨rfl, fun _ hm => nomatch hm⟩
    | some pair =>
      rcases pair with ⟨g, rest⟩
      have hspec := findUniquePre_spec hfind
      have hlt : rest.length < batch.length := findUniquePre_length_lt hfind
      have hle : rest.length ≤ n := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hlen)
      have hsub := ih g.nextHead rest hle
      rw [evalGovCommit_eq_some hfind]
      cases hpost : g.postTie head with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, fun _ hm => nomatch hm⟩
      | true =>
        simp only [↓reduceIte]
        refine ⟨⟨hspec.1, hpost, hsub.1⟩, ?_⟩
        intro x hx
        rcases hspec.2 with ⟨pfx, hbatch, _, _⟩
        rw [hbatch]
        rcases List.mem_cons.mp hx with rfl | hmore
        · exact List.mem_append_right pfx List.mem_cons_self
        · exact List.mem_append_right pfx (List.mem_cons_of_mem _ (hsub.2 x hmore))

/--
Theorem 22 (`histories.py` invariant 7 — a hail landing earlier never stands by naming a later hail):
Any hail landing strictly before the commit's first standing winner (and not appearing in the
suffix after it) NEVER appears in `(evalGovCommit head batch).1`.
-/
theorem evalGovCommit_only_sees_suffix_after_winner
    {head : HeadId} {batch : List GovCand} {g winner : GovCand} {rest : List GovCand}
    (hfind : findUniquePre head batch = some (winner, rest))
    (hdisj : g ∉ winner :: rest) :
    g ∉ (evalGovCommit head batch).1 := by
  rw [evalGovCommit_eq_some hfind]
  cases hpost : winner.postTie head with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact fun hm => nomatch hm
  | true =>
    simp only [↓reduceIte]
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hmore
    · exact hdisj List.mem_cons_self
    · have hsub := (evalGovCommit_sound rest.length winner.nextHead rest (Nat.le_refl _)).2 g hmore
      exact hdisj (List.mem_cons_of_mem _ hsub)

-- ============================================================================
-- Part F: Interleaved `pass.self` State Machine (Revocations Between Self-Hails)
-- ============================================================================

/-- One revocation event landing in the interleaved record stream (`define.revocation`). -/
structure RevEvent where
  key : KeyId
  kept : Nat → Bool

/-- An event in `pass.self` in exact landing order (`pass.self` + `define.falls`). -/
inductive SelfEvent where
  | selfHail
      (id : Nat)
      (sender : Address)
      (supersedes : Option Nat)
      (countingSigs : List KeyId)
      (otherFactsOk : Bool)
  | revoke (ev : RevEvent)

/-- A recorded `SELF-GOVERNANCE` hail in `pass.self`. -/
structure RecordedSelf where
  id : Nat
  sender : Address
  supersedes : Option Nat
  countingSigs : List KeyId
  stoodAtLanding : Bool
  alive : Bool
  deriving DecidableEq, Repr

/-- Whether key `k` on hail `hailId` has been revoked (without a keeping cut) in `revs`. -/
def isSigRevokedBy (revs : List RevEvent) (hailId : Nat) (k : KeyId) : Bool :=
  revs.any fun r => (r.key == k) && !r.kept hailId

/-- Whether hail `hailId` retains at least one unrevoked counting signature under `revs`. -/
def hasLiveSig (revs : List RevEvent) (hailId : Nat) (sigs : List KeyId) : Bool :=
  sigs.any fun k => !isSigRevokedBy revs hailId k

/-- Whether `target` is currently alive in `hails`. -/
def isAliveId (hails : List RecordedSelf) (target : Nat) : Bool :=
  hails.any fun h => (h.id == target) && h.alive

private theorem isAliveId_cons_of_tail (h : RecordedSelf) {older : List RecordedSelf} {p : Nat}
    (ht : isAliveId older p = true) : isAliveId (h :: older) p = true := by
  simp only [isAliveId, List.any_cons, Bool.or_eq_true]
  exact Or.inr ht

/--
The current standing `SELF-GOVERNANCE` hail of `sender` (`define.governing-state`):
since `hails` is stored newest-first, this is the first entry of `sender` with `alive = true`
(equivalently, the last standing hail of `sender` in landing order that has not fallen).
-/
def currentStanding (hails : List RecordedSelf) (sender : Address) : Option Nat :=
  match hails with
  | [] => none
  | h :: older =>
    if (h.sender == sender) && h.alive then some h.id
    else currentStanding older sender

/--
Single chronological pass recomputing `alive` after revocations (`define.falls`):
processes `older` first, then marks `h` alive iff `h.stoodAtLanding`, `hasLiveSig`,
and (if `h.supersedes = some p`) `p` is alive in `older'`.
-/
def recomputeNewestFirst (revs : List RevEvent) : List RecordedSelf → List RecordedSelf
  | [] => []
  | h :: older =>
    let older' := recomputeNewestFirst revs older
    let supAlive := match h.supersedes with
      | none => true
      | some p => isAliveId older' p
    let alive' := h.stoodAtLanding && hasLiveSig revs h.id h.countingSigs && supAlive
    { h with alive := alive' } :: older'

/-- Live state of `pass.self`. -/
structure SelfPassState where
  revs : List RevEvent
  hails : List RecordedSelf -- newest-first

def emptySelfPass : SelfPassState := { revs := [], hails := [] }

/-- One step of the interleaved `pass.self` state machine. -/
def stepSelfPass (st : SelfPassState) : SelfEvent → SelfPassState
  | SelfEvent.selfHail id sender sup sigs otherOk =>
    let stood := (sup == currentStanding st.hails sender) && otherOk && hasLiveSig st.revs id sigs
    let recHail : RecordedSelf := {
      id := id
      sender := sender
      supersedes := sup
      countingSigs := sigs
      stoodAtLanding := stood
      alive := stood
    }
    { st with hails := recHail :: st.hails }
  | SelfEvent.revoke ev =>
    let revs' := ev :: st.revs
    { revs := revs', hails := recomputeNewestFirst revs' st.hails }

/-- Execute an interleaved sequence of `SELF-GOVERNANCE` hails and revocations. -/
def runSelfPass (st : SelfPassState) : List SelfEvent → SelfPassState
  | [] => st
  | e :: rest => runSelfPass (stepSelfPass st e) rest

/-- Helper: `recomputeNewestFirst` is strictly idempotent. -/
theorem recomputeNewestFirst_idem (revs : List RevEvent) :
    ∀ hails, recomputeNewestFirst revs (recomputeNewestFirst revs hails) = recomputeNewestFirst revs hails := by
  intro hails
  induction hails with
  | nil => rfl
  | cons h older ih =>
    simp only [recomputeNewestFirst]
    rw [ih]

/-- Helper: if `currentStanding hails sender = some p`, then `isAliveId hails p = true`. -/
theorem currentStanding_isAliveId :
    ∀ {hails : List RecordedSelf} {sender : Address} {p : Nat},
      currentStanding hails sender = some p → isAliveId hails p = true := by
  intro hails
  induction hails with
  | nil => intro _ _ h; simp [currentStanding] at h
  | cons h older ih =>
    intro sender p hcs
    simp only [currentStanding] at hcs
    cases hmatch : ((h.sender == sender) && h.alive) with
    | true =>
      simp only [hmatch, ↓reduceIte, Option.some.injEq] at hcs
      subst hcs
      simp only [Bool.and_eq_true] at hmatch
      simp [isAliveId, hmatch.2]
    | false =>
      simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hcs
      exact isAliveId_cons_of_tail h (ih hcs)

/--
Global state invariant of `pass.self`: `st.hails` is ALWAYS at the exact `define.falls`
fixed point with respect to `st.revs`.
-/
def SelfPassInv (st : SelfPassState) : Prop :=
  st.hails = recomputeNewestFirst st.revs st.hails

theorem stepSelfPass_preserves_inv {st : SelfPassState} (hinv : SelfPassInv st) (ev : SelfEvent) :
    SelfPassInv (stepSelfPass st ev) := by
  cases ev with
  | revoke r =>
    simp only [SelfPassInv, stepSelfPass]
    exact (recomputeNewestFirst_idem (r :: st.revs) st.hails).symm
  | selfHail id sender sup sigs otherOk =>
    simp only [SelfPassInv, stepSelfPass, recomputeNewestFirst]
    rw [← hinv]
    cases hstood : ((sup == currentStanding st.hails sender) && otherOk && hasLiveSig st.revs id sigs) with
    | false => simp
    | true =>
      have hstood' := hstood
      simp only [Bool.and_eq_true, beq_iff_eq] at hstood'
      rcases hstood' with ⟨⟨hsup, _⟩, hsig⟩
      simp only [hsig, Bool.true_and]
      cases sup with
      | none => rfl
      | some p =>
        simp only [currentStanding_isAliveId hsup.symm]

/--
Theorem 23 (`pass.self` global fixed-point invariant across arbitrary interleaved streams):
After ANY interleaved sequence of `SELF-GOVERNANCE` hails and revocations, `SelfPassInv` holds.
-/
theorem runSelfPass_inv (events : List SelfEvent) :
    SelfPassInv (runSelfPass emptySelfPass events) := by
  suffices ∀ st, SelfPassInv st → SelfPassInv (runSelfPass st events) from
    this emptySelfPass rfl
  induction events with
  | nil => intro st h; exact h
  | cons e rest ih =>
    intro st h
    exact ih (stepSelfPass st e) (stepSelfPass_preserves_inv h e)

/-- Helper: adding a revocation can only decrease `hasLiveSig` and `alive`. -/
private theorem hasLiveSig_antitone_cons (r : RevEvent) (revs : List RevEvent)
    (id : Nat) (sigs : List KeyId) :
    hasLiveSig (r :: revs) id sigs = true → hasLiveSig revs id sigs = true := by
  simp only [hasLiveSig, List.any_eq_true, isSigRevokedBy, Bool.not_eq_true',
             List.any_cons, Bool.or_eq_false_iff]
  rintro ⟨k, hk, _, hnot⟩
  exact ⟨k, hk, hnot⟩

private theorem recompute_antitone_cons (r : RevEvent) (revs : List RevEvent) :
    ∀ (hails : List RecordedSelf),
      (∀ target, isAliveId (recomputeNewestFirst (r :: revs) hails) target = true →
                 isAliveId (recomputeNewestFirst revs hails) target = true) ∧
      (∀ target, (∀ h ∈ recomputeNewestFirst revs hails, h.id = target → h.alive = false) →
                 (∀ h ∈ recomputeNewestFirst (r :: revs) hails, h.id = target → h.alive = false)) := by
  intro hails
  induction hails with
  | nil =>
    exact ⟨fun _ h => h, fun _ _ _ hm => nomatch hm⟩
  | cons h older ih =>
    have hhead_mono :
        (h.stoodAtLanding && hasLiveSig (r :: revs) h.id h.countingSigs &&
          match h.supersedes with
          | none => true
          | some p => isAliveId (recomputeNewestFirst (r :: revs) older) p) = true →
        (h.stoodAtLanding && hasLiveSig revs h.id h.countingSigs &&
          match h.supersedes with
          | none => true
          | some p => isAliveId (recomputeNewestFirst revs older) p) = true := by
      simp only [Bool.and_eq_true]
      rintro ⟨⟨hstood, hsig⟩, hsup⟩
      refine ⟨⟨hstood, hasLiveSig_antitone_cons r revs h.id h.countingSigs hsig⟩, ?_⟩
      cases hsp : h.supersedes with
      | none => rfl
      | some p =>
        simp only [hsp] at hsup
        exact ih.1 p hsup
    constructor
    · intro target ht
      rw [recomputeNewestFirst, isAliveId, List.any_cons, Bool.or_eq_true] at ht
      rw [recomputeNewestFirst, isAliveId, List.any_cons, Bool.or_eq_true]
      rcases ht with hhd | htolder
      · left
        rw [Bool.and_eq_true] at hhd ⊢
        exact ⟨hhd.1, hhead_mono hhd.2⟩
      · exact Or.inr (ih.1 target htolder)
    · intro target hdead h' hm' hid'
      simp only [recomputeNewestFirst] at hm'
      rcases List.mem_cons.mp hm' with rfl | hmolder
      · simp only at hid' ⊢
        have hhead_dead :
            (h.stoodAtLanding && hasLiveSig revs h.id h.countingSigs &&
              match h.supersedes with
              | none => true
              | some p => isAliveId (recomputeNewestFirst revs older) p) = false := by
          exact hdead _ List.mem_cons_self hid'
        cases hcur : (h.stoodAtLanding && hasLiveSig (r :: revs) h.id h.countingSigs &&
            match h.supersedes with
            | none => true
            | some p => isAliveId (recomputeNewestFirst (r :: revs) older) p) with
        | false => rfl
        | true =>
          have := hhead_mono hcur
          rw [hhead_dead] at this
          exact Bool.noConfusion this
      · apply ih.2 target _ h' hmolder hid'
        intro x hx hidx
        exact hdead x (List.mem_cons_of_mem _ hx) hidx

/-- Predicate: no `selfHail` in `events` reuses `target` (`define.lands-once`). -/
def NoFreshId (target : Nat) (events : List SelfEvent) : Prop :=
  ∀ e ∈ events, ∀ id s sup sigs ok, e = SelfEvent.selfHail id s sup sigs ok → id ≠ target

/--
Theorem 24 (Full Interleaved No-Resurrection — `pass.self` + `define.falls`):
If hail `target` is dead (`alive = false` — whether void at landing OR fallen by an
earlier revocation) in a valid `pass.self` state `st`, and no later event reuses `target`
(`define.lands-once`), then after ANY subsequent interleaved sequence of `selfHail` and
`revoke` events, `target` REMAINS dead forever.
-/
theorem interleaved_dead_never_resurrects
    {st : SelfPassState} (hinv : SelfPassInv st) {target : Nat}
    (hdead : ∀ h ∈ st.hails, h.id = target → h.alive = false)
    {more : List SelfEvent} (hnoreuse : NoFreshId target more) :
    ∀ h ∈ (runSelfPass st more).hails, h.id = target → h.alive = false := by
  induction more generalizing st with
  | nil => exact hdead
  | cons ev rest ih =>
    have hinv' := stepSelfPass_preserves_inv hinv ev
    have hnoreuse_rest : NoFreshId target rest :=
      fun e he => hnoreuse e (List.mem_cons_of_mem _ he)
    apply ih hinv' _ hnoreuse_rest
    cases ev with
    | selfHail id s sup sigs ok =>
      intro h hm hid
      simp only [stepSelfPass] at hm
      rcases List.mem_cons.mp hm with rfl | hmolder
      · exfalso
        exact hnoreuse _ List.mem_cons_self id s sup sigs ok rfl hid
      · exact hdead h hmolder hid
    | revoke r =>
      simp only [stepSelfPass]
      have hdead' : ∀ h ∈ recomputeNewestFirst st.revs st.hails, h.id = target → h.alive = false := by
        rw [← hinv]; exact hdead
      exact (recompute_antitone_cons r st.revs st.hails).2 target hdead'

/--
Theorem 25 (`pass.self` surviving-hail soundness):
In any reachable `pass.self` state, every hail with `alive = true` stood where it landed,
still holds a live unrevoked counting signature under `st.revs`, and (if it names
`supersedes = some p`) its predecessor `p` is also `alive = true`.
-/
theorem interleaved_alive_sound {st : SelfPassState} (hinv : SelfPassInv st) :
    ∀ h ∈ st.hails, h.alive = true →
      h.stoodAtLanding = true ∧
      hasLiveSig st.revs h.id h.countingSigs = true ∧
      ∀ p, h.supersedes = some p → isAliveId st.hails p = true := by
  suffices ∀ hails, ∀ h ∈ recomputeNewestFirst st.revs hails, h.alive = true →
      h.stoodAtLanding = true ∧
      hasLiveSig st.revs h.id h.countingSigs = true ∧
      ∀ p, h.supersedes = some p → isAliveId (recomputeNewestFirst st.revs hails) p = true by
    intro h hm halive
    rw [hinv] at hm ⊢
    exact this st.hails h hm halive
  intro hails
  induction hails with
  | nil => intro _ hm; exact nomatch hm
  | cons x older ih =>
    intro h hm halive
    simp only [recomputeNewestFirst] at hm
    rcases List.mem_cons.mp hm with rfl | hmolder
    · simp only [Bool.and_eq_true] at halive
      refine ⟨halive.1.1, halive.1.2, ?_⟩
      intro p hp
      dsimp only at hp
      have h2 := halive.2
      rw [hp] at h2
      exact isAliveId_cons_of_tail _ h2
    · rcases ih h hmolder halive with ⟨hs, hsig, hsup⟩
      refine ⟨hs, hsig, ?_⟩
      intro p hp
      exact isAliveId_cons_of_tail _ (hsup p hp)

/--
Theorem 26 (`define.falls` fallback soundness):
Whenever `currentStanding st.hails sender = some id`, there is a live, unrevoked,
chain-intact hail of `sender` with that `id` in `st.hails`.
-/
theorem interleaved_currentStanding_sound {st : SelfPassState}
    {sender : Address} {id : Nat}
    (hcs : currentStanding st.hails sender = some id) :
    ∃ h ∈ st.hails, h.id = id ∧ h.sender = sender ∧ h.alive = true := by
  suffices ∀ hails, currentStanding hails sender = some id →
      ∃ h ∈ hails, h.id = id ∧ h.sender = sender ∧ h.alive = true from
    this st.hails hcs
  intro hails
  induction hails with
  | nil => intro h; simp [currentStanding] at h
  | cons x older ih =>
    intro h
    simp only [currentStanding] at h
    cases hm : ((x.sender == sender) && x.alive) with
    | true =>
      simp only [hm, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      exact ⟨x, List.mem_cons_self, h, hm.1, hm.2⟩
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨y, hy, hid, hs, ha⟩
      exact ⟨y, List.mem_cons_of_mem _ hy, hid, hs, ha⟩

/--
Theorem 27 (Interleaved revocation faithfulness witness — exact `review-2/3` behavior):
If `sg₁` stands, a revocation lands between `sg₁` and `sg₂` that takes `sg₁`'s key,
then:
- `sg₂` with `supersedes = none` sees `currentStanding = none` and STANDS;
- `sg₂'` with `supersedes = some 1` fails `names-own` and is VOID.
-/
theorem interleaved_revoke_between_self_hails :
    let e1 := SelfEvent.selfHail 1 "person.alice" none ["k1"] true
    let rev := SelfEvent.revoke { key := "k1", kept := fun _ => false }
    let e2_none := SelfEvent.selfHail 2 "person.alice" none ["k2"] true
    let e2_sup1 := SelfEvent.selfHail 2 "person.alice" (some 1) ["k2"] true
    currentStanding (runSelfPass emptySelfPass [e1, rev, e2_none]).hails "person.alice" = some 2 ∧
    currentStanding (runSelfPass emptySelfPass [e1, rev, e2_sup1]).hails "person.alice" = none := by
  decide

-- ============================================================================
-- Part G: Multi-Filer Vouching (`amendment-filers-and-cap`, `define.vouched`)
-- ============================================================================

/--
Multi-filer vouching selection (`define.vouched` under `amendment-filers-and-cap`):
Collect every listed filer of the team that has at least one verifying active key
in the hail's namespace. The hail is vouched iff EXACTLY ONE listed filer matches;
zero matching filers OR two or more matching filers both return `none` (void).
-/
def vouchHits {α : Type} (filers : List Address) (filerKeys : Address → List α) :
    List (Address × List α) :=
  filers.filterMap fun f =>
    let ks := filerKeys f
    if ks.isEmpty then none else some (f, ks)

def vouchSelect {α : Type} (filers : List Address) (filerKeys : Address → List α) :
    Option (Address × List α) :=
  match vouchHits filers filerKeys with
  | [single] => some single
  | _ => none

private theorem mem_vouchHits_iff {α : Type} {filers : List Address}
    {fk : Address → List α} {p : Address × List α} :
    p ∈ vouchHits filers fk ↔ p.1 ∈ filers ∧ p.2 = fk p.1 ∧ p.2 ≠ [] := by
  induction filers with
  | nil => simp [vouchHits]
  | cons f rest ih =>
    simp only [vouchHits, List.filterMap_cons] at ih ⊢
    cases hfk : fk f with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨hm, heq, hne⟩
        exact ⟨List.mem_cons_of_mem f hm, heq, hne⟩
      · rintro ⟨hm, heq, hne⟩
        rcases List.mem_cons.mp hm with rfl | hrest
        · rw [hfk] at heq; exact absurd heq hne
        · exact ⟨hrest, heq, hne⟩
    | cons k ks =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rw [ih]
      constructor
      · rintro (rfl | ⟨hm, heq, hne⟩)
        · exact ⟨Or.inl rfl, hfk.symm, List.cons_ne_nil k ks⟩
        · exact ⟨Or.inr hm, heq, hne⟩
      · rintro ⟨hm, heq, hne⟩
        rcases hm with hp1 | hrest
        · left
          rcases p with ⟨pa, pb⟩
          dsimp only at hp1 heq
          subst hp1
          rw [hfk] at heq
          subst heq
          rfl
        · right
          exact ⟨hrest, heq, hne⟩

/-- Theorem 28 (`define.vouched` empty filers): A team with no listed filers never vouches. -/
theorem vouchSelect_empty_filers {α : Type} (fk : Address → List α) :
    vouchSelect [] fk = none := rfl

/-- Theorem 29 (`define.vouched` zero signing filers): If no listed filer signs, vouching is void. -/
theorem vouchSelect_zero_matches {α : Type} {filers : List Address} {fk : Address → List α}
    (hzero : ∀ f ∈ filers, fk f = []) :
    vouchSelect filers fk = none := by
  unfold vouchSelect
  have hnil : vouchHits filers fk = [] := by
    cases hh : vouchHits filers fk with
    | nil => rfl
    | cons p rest =>
      have hp : p ∈ vouchHits filers fk := by rw [hh]; exact List.mem_cons_self
      rcases mem_vouchHits_iff.mp hp with ⟨hmem, heq, hne⟩
      rw [hzero p.1 hmem] at heq
      exact absurd heq hne
  rw [hnil]

/--
Theorem 30 (`define.vouched` two-filer ambiguity fails closed):
If two distinct listed filers `f₁ ≠ f₂` both verify signatures on an unsigned bot's hail,
`vouchSelect` MUST return `none` (void — neither filer wins by list order).
-/
theorem vouchSelect_two_distinct_void {α : Type} {filers : List Address} {fk : Address → List α}
    {f₁ f₂ : Address}
    (h₁ : f₁ ∈ filers) (h₂ : f₂ ∈ filers) (hne : f₁ ≠ f₂)
    (hk₁ : fk f₁ ≠ []) (hk₂ : fk f₂ ≠ []) :
    vouchSelect filers fk = none := by
  unfold vouchSelect
  have hm₁ : (f₁, fk f₁) ∈ vouchHits filers fk := mem_vouchHits_iff.mpr ⟨h₁, rfl, hk₁⟩
  have hm₂ : (f₂, fk f₂) ∈ vouchHits filers fk := mem_vouchHits_iff.mpr ⟨h₂, rfl, hk₂⟩
  cases hh : vouchHits filers fk with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hh] at hm₁ hm₂
      simp only [List.mem_singleton] at hm₁ hm₂
      have heq : (f₁, fk f₁) = (f₂, fk f₂) := hm₁.trans hm₂.symm
      exact absurd (congrArg Prod.fst heq) hne
    | cons b more => rfl

/--
Theorem 31 (`define.vouched` soundness & listed-filer exclusivity):
Whenever `vouchSelect filers fk = some (f, ks)`:
1. `f` is a listed filer (`f ∈ filers`),
2. `ks = fk f` and `ks ≠ []`, and
3. NO other listed filer `g ≠ f` signed the hail (`fk g = []`).
-/
theorem vouchSelect_sound {α : Type} {filers : List Address} {fk : Address → List α}
    {f : Address} {ks : List α}
    (hsel : vouchSelect filers fk = some (f, ks)) :
    f ∈ filers ∧ ks = fk f ∧ ks ≠ [] ∧ ∀ g ∈ filers, g ≠ f → fk g = [] := by
  unfold vouchSelect at hsel
  cases hh : vouchHits filers fk with
  | nil => simp [hh] at hsel
  | cons a rest =>
    cases rest with
    | cons b more => simp [hh] at hsel
    | nil =>
      simp only [hh, Option.some.injEq] at hsel
      subst hsel
      have ha : (f, ks) ∈ vouchHits filers fk := by rw [hh]; exact List.mem_cons_self
      rcases mem_vouchHits_iff.mp ha with ⟨hmem, heq, hne⟩
      refine ⟨hmem, heq, hne, ?_⟩
      intro g hg hgf
      cases hkg : fk g with
      | nil => rfl
      | cons k' ks' =>
        have hgm : (g, fk g) ∈ vouchHits filers fk :=
          mem_vouchHits_iff.mpr ⟨hg, rfl, by rw [hkg]; exact List.cons_ne_nil k' ks'⟩
        rw [hh] at hgm
        simp only [List.mem_singleton] at hgm
        exact absurd (congrArg Prod.fst hgm) hgf

/--
Theorem 32 (`define.vouched` unique listed filer stands):
If `filers` has no duplicates (`filers.Nodup`), `f ∈ filers` has non-empty verifying keys,
and no other listed filer signs, then `vouchSelect filers fk = some (f, fk f)`.
-/
theorem vouchSelect_unique_filer_stands {α : Type} {filers : List Address} {fk : Address → List α}
    {f : Address}
    (hnodup : filers.Nodup) (hf : f ∈ filers) (hkf : fk f ≠ [])
    (huniq : ∀ g ∈ filers, g ≠ f → fk g = []) :
    vouchSelect filers fk = some (f, fk f) := by
  unfold vouchSelect
  have hh_eq : vouchHits filers fk = [(f, fk f)] := by
    induction filers with
    | nil => exact nomatch hf
    | cons a rest ih =>
      rw [List.nodup_cons] at hnodup
      rcases hnodup with ⟨hanot, hnodup_rest⟩
      simp only [vouchHits, List.filterMap_cons]
      rcases List.mem_cons.mp hf with rfl | hrest
      · cases hka : fk f with
        | nil => exact absurd hka hkf
        | cons k ks =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have hrest_empty : vouchHits rest fk = [] := by
            cases hr : vouchHits rest fk with
            | nil => rfl
            | cons p ps =>
              have hp : p ∈ vouchHits rest fk := by rw [hr]; exact List.mem_cons_self
              rcases mem_vouchHits_iff.mp hp with ⟨hpm, hpeq, hpne⟩
              have hne : p.1 ≠ f := fun heq => hanot (heq ▸ hpm)
              have hz := huniq p.1 (List.mem_cons_of_mem f hpm) hne
              rw [hz] at hpeq
              exact absurd hpeq hpne
          simp only [vouchHits] at hrest_empty
          rw [hrest_empty]
      · have hne : a ≠ f := fun heq => hanot (heq ▸ hrest)
        have hka : fk a = [] := huniq a List.mem_cons_self hne
        simp only [hka, List.isEmpty_nil, ↓reduceIte]
        exact ih hnodup_rest hrest (fun g hg hgf => huniq g (List.mem_cons_of_mem a hg) hgf)
  rw [hh_eq]

/--
Theorem 33 (`define.vouched` single-element list equivalence):
A 1-element `teams.<team>.filers = [f]` behaves identically to a single filer.
-/
theorem vouchSelect_singleton_equiv {α : Type} (f : Address) (fk : Address → List α) :
    vouchSelect [f] fk = if (fk f).isEmpty then none else some (f, fk f) := by
  unfold vouchSelect vouchHits
  cases h : fk f <;> simp [List.filterMap, h]

end HailProofs.Kernel2
