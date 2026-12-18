import HailProofs.Basic
import HailProofs.Json
import HailProofs.Kernel1Landing
import HailProofs.Kernel2Governance
import HailProofs.Kernel3Matters
import HailProofs.Kernel4AsksAndSessions
import HailProofs.Oracle

/-!
# Machine-Checked Refinement Proofs & Non-Vacuity Witnesses for `HailProofs.Oracle`

This module provides **Kind 2** proofs (theorems over `HailProofs.Oracle`'s own
executable functions and end-to-end `Oracle.replay` witnesses), bridging specific
executable entry points to the formal kernels (`Kernel1Landing`, `Kernel2Governance`,
`Kernel3Matters`, `Kernel4AsksAndSessions`).

## Proof Provenance Boundary (Three Kinds of Theorems)

Theorems in `HailProofs` fall into three distinct kinds and must be cited accordingly:

1. **Kind 1 — Direct-Execution Kernel Functions** (called directly by `Oracle.lean`):
   - `Kernel1.isIdHolderBool`, `Kernel1.bytePathLt`
   - `Kernel2.vouchSelect` (multi-filer vouching under `amendment-filers-and-cap`)
   - `Kernel3.grantInForce` (via exact equality theorems `oracle_grantInForce_*_eq_kernel3`)
   - `Kernel4.turnBefore`, `Kernel4.clash`, `Kernel4.usageDelta`
2. **Kind 2 — Executable Refinement Theorems & End-to-End Witnesses** (this file):
   - Kernel 1 bridge: `oracle_computeSpent_iff_duplicate`, `oracle_not_spent_readable_iff_holdsId`,
     `oracle_spent_never_stops`, `oracle_findStopIdx_before_no_stop`, `oracle_findStopIdx_at_blocks_suffix`
   - Kernel 2 bridge: `oracle_judgeGovernance_none_validStep`, `oracle_stepGovPass_preserves_inv`,
     `oracle_runGovLoop_validChain`, `oracle_runGovLoop_kind_constant`, `oracle_unsigned_never_falls`,
     `oracle_verdict_never_vouched`, `oracle_vouch_two_filers_void`, `oracle_vouch_unique_listed_filer_sound`
   - Kernel 3 bridge: `oracle_grantInForce_none_eq_kernel3`, `oracle_grantInForce_some_eq_kernel3`,
     `oracle_applyMatterDoes_absent_noop`, `oracle_applyMatterDoes_monotone`,
     `oracle_grant_never_revives_after_close`
   - Kernel 4 bridge: `oracle_claimed_decision_unusable`, `oracle_lapsed_decision_unusable`,
     `oracle_closed_terminal_ask_rejects_decision`, `oracle_closeRival_some_of_clash`,
     `oracle_fStartRoom_iff_lt_cap`, `oracle_fStartRoom_false_at_cap`
   - 8 kernel-checked constructive end-to-end witnesses over `Oracle.replay` (including
     `witness_kernel4_usage_cumulative_and_reset` pinning `projectUsage` argument order)
3. **Kind 3 — Standalone Model Proofs** (NOT proven linked to `Oracle.lean`):
   The remaining kernel theorems — `Kernel1` (`IsAncestor`, `IsParent`), `Kernel2` (`inTie`,
   `standsAgainstHead`, `evalGovCommit`, `fallIter`, `fallStep`, `SelfPassInv`, `stepSelfPass`,
   `currentStanding`, `ordinarySurvives`, `CoverRulePasses`), `Kernel3` (`ValidMatterTrace`,
   `Acyclic`, `ClosedLinks`, `replayMatters`, `applyAction`), and `Kernel4` (`thingsClash`,
   `inTurnTie`, `decisionOpenOk`, `decUsable`, `decCanExpire`, `askLiftsStop`, `BotSessionsInv`,
   `HoldsExclusive`, `applyStart`/`Claim`/`Release`/`End`/`GovTrim`) — are proofs over
   abstract models of the specification rules. For those areas, executable conformance rests
   on the 616 held record vectors (`scripts/run_oracle.py`, `modelled-rules.toml`, out of 786),
   not on a refinement proof.

Zero `sorry`, zero `native_decide`, zero extra axioms.
-/

namespace HailProofs.OracleRefinement

open HailProofs
open HailProofs.Json
open HailProofs.Kernel1
open HailProofs.Kernel2
open HailProofs.Kernel3
open HailProofs.Kernel4
open HailProofs.Oracle

-- ============================================================================
-- Helper List Lemmas (pure Init)
-- ============================================================================

private theorem find?_some_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.find? p = some x) : x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons a rest ih =>
    simp only [List.find?] at h
    cases hpa : p a with
    | true =>
      simp only [hpa, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, hpa⟩
    | false =>
      simp only [hpa] at h
      rcases ih h with ⟨hm, hp⟩
      exact ⟨List.mem_cons_of_mem a hm, hp⟩

private theorem lookupAssoc_some_mem {α : Type} {xs : List (String × α)} {k : String} {v : α}
    (h : lookupAssoc xs k = some v) : (k, v) ∈ xs := by
  unfold lookupAssoc at h
  cases hf : xs.find? (fun p => p.1 == k) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.some.injEq] at h
    rcases find?_some_mem hf with ⟨hmem, hpred⟩
    simp only [beq_iff_eq] at hpred
    rcases p with ⟨pk, pv⟩
    dsimp only at hpred h
    subst hpred; subst h
    exact hmem

private theorem contains_eq_true_iff_mem {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α} :
    xs.contains x = true ↔ x ∈ xs := by
  simp

-- ============================================================================
-- 1. Kernel 1 Refinement: `define.lands-once` & `define.later-version`
-- ============================================================================

/--
Refinement Theorem 1 (`define.lands-once` duplicate equivalence):
`Oracle.computeSpent` marks a file spent iff it satisfies `Kernel1.isDuplicate`.
-/
theorem oracle_computeSpent_iff_duplicate
    {allFiles : List LandedFile} {commitIdx : Nat} {h : HailInput}
    (hmem : toLandedFile commitIdx h ∈ allFiles) :
    computeSpent allFiles commitIdx h = true ↔
      isDuplicate allFiles (toLandedFile commitIdx h) := by
  unfold computeSpent
  cases hid : h.readableId with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, id, hrid, _⟩
    simp [toLandedFile, hid] at hrid
  | some id =>
    simp only [Bool.not_eq_true']
    constructor
    · intro hfalse
      have hrid : (toLandedFile commitIdx h).readableId = some id := by
        simp [toLandedFile, hid]
      rcases readableId_holds_or_duplicate hmem hrid with hholds | hdup
      · have htrue := (isIdHolderBool_iff_holdsId hmem).mpr hholds
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
      · exact hdup
    · intro hdup
      have hnh := duplicate_not_holdsId hdup
      cases hb : isIdHolderBool allFiles (toLandedFile commitIdx h) with
      | false => rfl
      | true => exact absurd ((isIdHolderBool_iff_holdsId hmem).mp hb) hnh

/--
Refinement Theorem 2 (`define.lands-once` ownership equivalence):
A file with a readable id is NOT marked spent by `Oracle.computeSpent` iff it satisfies `Kernel1.holdsId`.
-/
theorem oracle_not_spent_readable_iff_holdsId
    {allFiles : List LandedFile} {commitIdx : Nat} {h : HailInput} {id : HailId}
    (hmem : toLandedFile commitIdx h ∈ allFiles)
    (hid : h.readableId = some id) :
    computeSpent allFiles commitIdx h = false ↔
      holdsId allFiles (toLandedFile commitIdx h) := by
  unfold computeSpent
  rw [hid]
  simp only [Bool.not_eq_false']
  exact isIdHolderBool_iff_holdsId hmem

/--
Refinement Theorem 3 (`define.lands-once` never stops reading):
Any file marked spent by `Oracle.computeSpent` can never trigger `Kernel1.isStopFile`.
-/
theorem oracle_spent_never_stops
    {allFiles : List LandedFile} {commitIdx : Nat} {h : HailInput}
    (hmem : toLandedFile commitIdx h ∈ allFiles)
    (hspent : computeSpent allFiles commitIdx h = true) :
    ¬ isStopFile allFiles (toLandedFile commitIdx h) :=
  duplicate_never_stops ((oracle_computeSpent_iff_duplicate hmem).mp hspent)

/-- Helper predicate: every landed entry's `spent` flag matches `Kernel1.isDuplicate` on `kf`. -/
def SpentMatchesKernel (landed : Array LandedHail) : Prop :=
  let kf := landed.toList.map (fun lh => toLandedFile lh.commitIdx lh.input)
  ∀ (i : Nat) (hi : i < landed.size),
    landed[i].spent = true ↔ isDuplicate kf (toLandedFile landed[i].commitIdx landed[i].input)

private theorem findStopIdx_go_no_stop_before (landed : Array LandedHail)
    (hm : SpentMatchesKernel landed) :
    ∀ (fuel x : Nat), landed.size ≤ x + fuel →
      ∀ (k : Nat) (hk : k < landed.size), x ≤ k → k < findStopIdx.go landed fuel x →
        ¬ isStopFile (landed.toList.map (fun lh => toLandedFile lh.commitIdx lh.input))
            (toLandedFile landed[k].commitIdx landed[k].input) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hbound k hk hxk _
    omega
  | succ fuel ih =>
    intro x hbound k hk hxk hklt
    simp only [findStopIdx.go] at hklt
    by_cases hlt : x < landed.size
    · simp only [hlt, ↓reduceDIte] at hklt
      cases hcond : (!landed[x].spent && isNotJudged landed[x].input.verdict && landed[x].input.isGovOrUnderGov) with
      | true =>
        simp only [hcond, ↓reduceIte] at hklt
        exact absurd hklt (Nat.not_lt_of_ge hxk)
      | false =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hklt
        by_cases heq : k = x
        · subst heq
          rintro ⟨hndup, hgov, cause, hnj⟩
          have hnotspent : landed[k].spent = false := by
            cases hs : landed[k].spent with
            | false => rfl
            | true => exact absurd ((hm k hk).mp hs) hndup
          have hnjBool : isNotJudged landed[k].input.verdict = true := by
            simp [toLandedFile] at hnj
            simp [isNotJudged, hnj]
          have hgov' : landed[k].input.isGovOrUnderGov = true := by
            simpa [toLandedFile] using hgov
          simp [hnotspent, hnjBool, hgov'] at hcond
        · have hx1 : x + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hxk (Ne.symm heq))
          exact ih (x + 1) (by omega) k hk hx1 hklt
    · exact absurd hk (by omega)

private theorem findStopIdx_go_is_stop_at (landed : Array LandedHail)
    (hm : SpentMatchesKernel landed) :
    ∀ (fuel x : Nat) (hstop : findStopIdx.go landed fuel x < landed.size),
      isStopFile (landed.toList.map (fun lh => toLandedFile lh.commitIdx lh.input))
        (toLandedFile landed[findStopIdx.go landed fuel x].commitIdx
          landed[findStopIdx.go landed fuel x].input) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hstop
    simp only [findStopIdx.go] at hstop
    exact absurd hstop (Nat.lt_irrefl _)
  | succ fuel ih =>
    intro x hstop
    have hrec := hstop
    simp only [findStopIdx.go] at hrec
    by_cases hlt : x < landed.size
    · simp only [hlt, ↓reduceDIte] at hrec
      cases hcond : (!landed[x].spent && isNotJudged landed[x].input.verdict && landed[x].input.isGovOrUnderGov) with
      | true =>
        have hgo_eq : findStopIdx.go landed (fuel + 1) x = x := by
          simp [findStopIdx.go, hlt, hcond]
        simp only [hgo_eq]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨hnotsp, hnjBool⟩, hgov⟩
        refine ⟨?_, by simpa [toLandedFile] using hgov, ?_⟩
        · intro hdup
          have hsp := (hm x hlt).mpr hdup
          rw [hnotsp] at hsp
          exact Bool.noConfusion hsp
        · cases hv : landed[x].input.verdict with
          | pass => simp [isNotJudged, hv] at hnjBool
          | fault _ => simp [isNotJudged, hv] at hnjBool
          | notJudged cause => exact ⟨cause, by simp [toLandedFile, hv]⟩
      | false =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hrec
        have hgo_eq : findStopIdx.go landed (fuel + 1) x = findStopIdx.go landed fuel (x + 1) := by
          simp [findStopIdx.go, hlt, hcond]
        simp only [hgo_eq]
        exact ih (x + 1) hrec
    · simp only [hlt, ↓reduceDIte] at hrec
      exact absurd hrec (Nat.lt_irrefl _)

/--
Refinement Theorem 4 (`define.later-version` prefix soundness for `Oracle.findStopIdx`):
No index `1 ≤ k < Oracle.findStopIdx landed` is a `Kernel1.isStopFile`.
-/
theorem oracle_findStopIdx_before_no_stop (landed : Array LandedHail)
    (hm : SpentMatchesKernel landed) {k : Nat} (hk : k < landed.size)
    (hk1 : 1 ≤ k) (hklt : k < findStopIdx landed) :
    ¬ isStopFile (landed.toList.map (fun lh => toLandedFile lh.commitIdx lh.input))
        (toLandedFile landed[k].commitIdx landed[k].input) :=
  findStopIdx_go_no_stop_before landed hm landed.size 1 (by omega) k hk hk1 hklt

/--
Refinement Theorem 5 (`define.later-version` stop-point soundness for `Oracle.findStopIdx`):
Whenever `s := Oracle.findStopIdx landed < landed.size`, the file at `s` satisfies
`Kernel1.isStopFile`, so by `Kernel1.stop_blocks_self_and_suffix` no index `j ≥ s`
lies in `Kernel1.BeforeStop`.
-/
theorem oracle_findStopIdx_at_blocks_suffix (landed : Array LandedHail)
    (hm : SpentMatchesKernel landed)
    (hstop : findStopIdx landed < landed.size) :
    let kf := landed.toList.map (fun lh => toLandedFile lh.commitIdx lh.input)
    ∀ j, findStopIdx landed ≤ j → ¬ BeforeStop kf j := by
  intro kf j hj
  have hlen : kf.length = landed.size := by simp [kf]
  have hs_kf : findStopIdx landed < kf.length := by rw [hlen]; exact hstop
  have hget : kf[findStopIdx landed]'hs_kf =
      toLandedFile landed[findStopIdx landed].commitIdx landed[findStopIdx landed].input := by
    simp [kf]
  have his : isStopFile kf (kf[findStopIdx landed]'hs_kf) := by
    rw [hget]
    exact findStopIdx_go_is_stop_at landed hm landed.size 1 hstop
  exact stop_blocks_self_and_suffix hs_kf his hj

-- ============================================================================
-- 2. Kernel 2 Refinement: `pass.governance` & `rule.governance` → `ValidGovChain`
-- ============================================================================

/-- Project an executable `Oracle` governing hail + body into `Kernel2.GovState`. -/
def toKernelGovState (lh : LandedHail) (doc : GovBody) : GovState :=
  { ref := { id := lh.input.readableId.getD "", hash := lh.input.sha256 }
    kind := doc.kind
    signing := doc.signing
    rootKeys := if doc.hasRootKeys then doc.rootKeys.map (fun rk => rk.keyId) else []
    retiredPeople := doc.retiredPeople.map Prod.fst
    retiredIdentities := doc.retiredIdentities.map Prod.fst
    retiredKeys := doc.retiredKeys.map (fun e => (e.name, e.keyId))
    revokedKeys := doc.revokedKeys.map (fun e =>
      { entryName := e.name, keyId := e.keyId, cuts := e.cuts.filterMap parseHailRef })
    presentSenders := allListedSenders doc
    coveredSenders := coveredIn doc }

/-- Layer-2 body well-formedness enforced by `body.py` (`define.values` & TOML table uniqueness). -/
structure GovBodyWellFormed (doc : GovBody) : Prop where
  rootKeysNonEmpty : doc.hasRootKeys = true → doc.rootKeys ≠ []
  revokedNamesUnique : ∀ e₁ ∈ doc.revokedKeys, ∀ e₂ ∈ doc.revokedKeys, e₁.name = e₂.name → e₁ = e₂
  retiredNamesUnique : ∀ e₁ ∈ doc.retiredKeys, ∀ e₂ ∈ doc.retiredKeys, e₁.name = e₂.name → e₁ = e₂

/-- Layer-2 structural faithfulness: canonical raw TOML equality determines parsed `keyId`/`cuts`. -/
structure RawTableFaithful (headDoc nextDoc : GovBody) : Prop where
  retiredFaithful : ∀ e₁ ∈ headDoc.retiredKeys, ∀ e₂ ∈ nextDoc.retiredKeys,
    e₁.name = e₂.name → canonEq e₁.raw e₂.raw = true → e₁.keyId = e₂.keyId
  revokedFaithful : ∀ e₁ ∈ headDoc.revokedKeys, ∀ e₂ ∈ nextDoc.revokedKeys,
    e₁.name = e₂.name → canonEq e₁.raw e₂.raw = true → e₁.keyId = e₂.keyId ∧ e₁.cuts = e₂.cuts

private theorem jsonTableKept_keys {headTbl nextTbl : List (String × Json)}
    (h : jsonTableKept headTbl nextTbl = true) :
    ∀ k ∈ headTbl.map Prod.fst, k ∈ nextTbl.map Prod.fst := by
  intro k hk
  rcases List.mem_map.mp hk with ⟨⟨kn, kv⟩, hmem, rfl⟩
  simp only [jsonTableKept, List.all_eq_true] at h
  have hlook := h (kn, kv) hmem
  cases hlu : lookupAssoc nextTbl kn with
  | none => simp [hlu] at hlook
  | some v' =>
    have hmem' := lookupAssoc_some_mem hlu
    exact List.mem_map.mpr ⟨(kn, v'), hmem', rfl⟩

private theorem hasCover_implies_hasRootKeys {doc : GovBody} {s : String}
    (h : hasCover doc s = true) : doc.hasRootKeys = true := by
  unfold hasCover at h
  cases hr : doc.hasRootKeys with
  | false => simp [hr] at h
  | true => rfl

/-- Fast extraction of the five chain-invariant facts whenever `judgeGovernance = none`. -/
private theorem judgeGovernance_none_facts
    {landed : Array LandedHail} {place : List (String × Nat)} {stopIdx : Nat}
    {judgedGov : List (Nat × (Bool × Nat))}
    {g : LandedHail} {gDoc : GovBody} {head : LandedHail} {headDoc : GovBody}
    {rootHistory : List KeyId} {hadCover : List String}
    (h : judgeGovernance landed place stopIdx judgedGov g gDoc head headDoc rootHistory hadCover = none) :
    fRecordFixed gDoc headDoc = true ∧
    fTablesKept gDoc headDoc = true ∧
    fRevokedOnce gDoc headDoc = true ∧
    fCoverKept gDoc hadCover = true ∧
    fRootNotRevoked gDoc rootHistory = true := by
  unfold judgeGovernance at h
  cases h1 : fNamesHead g.input head <;> simp only [h1, Bool.not_false, Bool.not_true, ↓reduceIte] at h
  · cases h
  cases h2 : fRecordFixed gDoc headDoc <;> simp only [h2, Bool.not_false, Bool.not_true, ↓reduceIte] at h
  · cases h
  cases h3 : fMayGovern g.input headDoc <;> simp only [h3, Bool.not_false, Bool.not_true, ↓reduceIte] at h
  · cases h
  cases h4 : fRootSigned g.input gDoc headDoc <;> simp only [h4, Bool.not_false, Bool.not_true, ↓reduceIte] at h
  · cases h
  cases h5 : findGovRival landed stopIdx judgedGov g head headDoc <;> simp only [h5] at h
  · cases h6 : fRootKeysProven g.input gDoc headDoc <;> simp only [h6, Bool.not_false, Bool.not_true, ↓reduceIte] at h
    · cases h
    cases h7 : fTablesKept gDoc headDoc <;> simp only [h7, Bool.not_false, Bool.not_true, ↓reduceIte] at h
    · cases h
    cases h8 : fRevokedOnce gDoc headDoc <;> simp only [h8, Bool.not_false, Bool.not_true, ↓reduceIte] at h
    · cases h
    cases h9 : fLeavesListed gDoc headDoc <;> simp only [h9, Bool.not_false, Bool.not_true, ↓reduceIte] at h
    · cases h
    cases h10 : fCoverKept gDoc hadCover <;> simp only [h10, Bool.not_false, Bool.not_true, ↓reduceIte] at h
    · cases h
    cases h11 : fRootNotRevoked gDoc rootHistory <;> simp only [h11, Bool.not_false, Bool.not_true, ↓reduceIte] at h
    · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

private theorem recordKind_beq_eq {a b : RecordKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem signingMode_beq_eq {a b : SigningMode} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem signingMode_bne_ne {a b : SigningMode} (h : (a != b) = true) : a ≠ b := by
  cases a <;> cases b <;> intro heq <;> cases heq <;> cases h

/--
Refinement Theorem 6 (`rule.governance` → `Kernel2.ValidGovStep`):
Whenever the executable oracle's `judgeGovernance` accepts `g` (`= none`) against
standing chain `standing` (whose head is `(head, headDoc)`), the projected step
satisfies `Kernel2.ValidGovStep`.
-/
theorem oracle_judgeGovernance_none_validStep
    {landed : Array LandedHail} {place : List (String × Nat)} {stopIdx : Nat}
    {judgedGov : List (Nat × (Bool × Nat))}
    {standing : List (LandedHail × GovBody)}
    {head : LandedHail} {headDoc : GovBody}
    {g : LandedHail} {gDoc : GovBody}
    {rootHistory : List KeyId} {hadCover : List String}
    (hheadIn : (head, headDoc) ∈ standing)
    (hrootsHist : ∀ p ∈ standing, ∀ rk ∈ p.2.rootKeys, rk.keyId ∈ rootHistory)
    (hcoverHist : ∀ p ∈ standing, ∀ s ∈ coveredIn p.2, s ∈ hadCover)
    (hwfG : GovBodyWellFormed gDoc)
    (hfaith : RawTableFaithful headDoc gDoc)
    (hpass : judgeGovernance landed place stopIdx judgedGov g gDoc head headDoc rootHistory hadCover = none) :
    ValidGovStep
      (standing.reverse.map (fun p => toKernelGovState p.1 p.2))
      (toKernelGovState head headDoc)
      (toKernelGovState g gDoc) := by
  rcases judgeGovernance_none_facts hpass with ⟨hrf, htk, hro, hck, hrnr⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- headInHistory
    exact List.mem_map.mpr ⟨(head, headDoc), List.mem_reverse.mpr hheadIn, rfl⟩
  · -- RecordFixed
    simp only [fRecordFixed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hrf
    rcases hrf with ⟨⟨hkind, hsig⟩, hrk⟩
    refine ⟨recordKind_beq_eq hkind, ?_, ?_⟩
    · intro henf
      rcases hsig with h | h
      · exact signingMode_beq_eq h
      · exact absurd henf (signingMode_bne_ne h)
    · intro hne
      simp only [toKernelGovState] at hne ⊢
      have hheadNamed : headDoc.hasRootKeys = true := by
        cases hh : headDoc.hasRootKeys with
        | true => rfl
        | false => simp [hh] at hne
      have hgNamed : gDoc.hasRootKeys = true := by
        rcases hrk with h | h
        · exact h
        · rw [hheadNamed] at h; exact Bool.noConfusion h
      simp only [hgNamed, ↓reduceIte]
      intro hempty
      exact hwfG.rootKeysNonEmpty hgNamed (List.map_eq_nil_iff.mp hempty)
  · -- TablesKept
    simp only [fTablesKept, Bool.and_eq_true] at htk
    rcases htk with ⟨⟨⟨hrp, hri⟩, hrk⟩, hrv⟩
    refine ⟨jsonTableKept_keys hrp, jsonTableKept_keys hri, ?_, ?_⟩
    · -- retiredKeys
      intro pair hpair
      simp only [toKernelGovState, List.mem_map] at hpair ⊢
      rcases hpair with ⟨e, he, rfl⟩
      simp only [jsonTableKept, List.all_eq_true] at hrk
      have hlook := hrk (e.name, e.raw) (List.mem_map.mpr ⟨e, he, rfl⟩)
      cases hlu : lookupAssoc (gDoc.retiredKeys.map (fun x => (x.name, x.raw))) e.name with
      | none => simp [hlu] at hlook
      | some raw' =>
        simp only [hlu] at hlook
        have hmem_raw := lookupAssoc_some_mem hlu
        rcases List.mem_map.mp hmem_raw with ⟨e', he', heq⟩
        have hname : e'.name = e.name := congrArg Prod.fst heq
        have hraw : e'.raw = raw' := congrArg Prod.snd heq
        rw [← hraw] at hlook
        have hkid := hfaith.retiredFaithful e he e' he' hname.symm hlook
        exact ⟨e', he', by rw [hname, hkid]⟩
    · -- revokedKeys
      intro entry hentry
      simp only [toKernelGovState, List.mem_map] at hentry ⊢
      rcases hentry with ⟨e, he, rfl⟩
      simp only [jsonTableKept, List.all_eq_true] at hrv
      have hlook := hrv (e.name, e.raw) (List.mem_map.mpr ⟨e, he, rfl⟩)
      cases hlu : lookupAssoc (gDoc.revokedKeys.map (fun x => (x.name, x.raw))) e.name with
      | none => simp [hlu] at hlook
      | some raw' =>
        simp only [hlu] at hlook
        have hmem_raw := lookupAssoc_some_mem hlu
        rcases List.mem_map.mp hmem_raw with ⟨e', he', heq⟩
        have hname : e'.name = e.name := congrArg Prod.fst heq
        have hraw : e'.raw = raw' := congrArg Prod.snd heq
        rw [← hraw] at hlook
        rcases hfaith.revokedFaithful e he e' he' hname.symm hlook with ⟨hkid, hcuts⟩
        exact ⟨e', he', by simp [hname, hkid, hcuts]⟩
  · -- RevokedOnce
    intro e he hnotInHead e' he'
    simp only [toKernelGovState, List.mem_map] at he he'
    rcases he with ⟨re, hre, rfl⟩
    rcases he' with ⟨re', hre', rfl⟩
    dsimp only
    have hnotName : ¬ (headDoc.revokedKeys.map (fun x => x.name)).contains re.name = true := by
      intro hhas
      have hmemN := contains_eq_true_iff_mem.mp hhas
      rcases List.mem_map.mp hmemN with ⟨eh, heh, hnameEq⟩
      simp only [fTablesKept, Bool.and_eq_true] at htk
      have hrv := htk.2
      simp only [jsonTableKept, List.all_eq_true] at hrv
      have hlook := hrv (eh.name, eh.raw) (List.mem_map.mpr ⟨eh, heh, rfl⟩)
      cases hlu : lookupAssoc (gDoc.revokedKeys.map (fun x => (x.name, x.raw))) eh.name with
      | none => simp [hlu] at hlook
      | some raw' =>
        simp only [hlu] at hlook
        have hmem_raw := lookupAssoc_some_mem hlu
        rcases List.mem_map.mp hmem_raw with ⟨eg, heg, heq⟩
        have hnameG : eg.name = eh.name := congrArg Prod.fst heq
        have hrawG : eg.raw = raw' := congrArg Prod.snd heq
        rw [← hrawG] at hlook
        have heg_eq_re : eg = re := hwfG.revokedNamesUnique eg heg re hre (hnameG.trans hnameEq)
        subst heg_eq_re
        rcases hfaith.revokedFaithful eh heh eg heg hnameG.symm hlook with ⟨hkid, hcuts⟩
        apply hnotInHead
        simp only [toKernelGovState, List.mem_map]
        exact ⟨eh, heh, by simp [hnameEq, hkid, hcuts]⟩
    simp only [fRevokedOnce, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hro
    have h1 := hro re hre
    rcases h1 with hhas | hnotId
    · exact absurd hhas hnotName
    · intro hkidEq
      have hmemId : re.keyId ∈ headDoc.revokedKeys.map (fun x => x.keyId) :=
        List.mem_map.mpr ⟨re', hre', hkidEq⟩
      have hcont := contains_eq_true_iff_mem.mpr hmemId
      rw [hcont] at hnotId
      exact Bool.noConfusion hnotId
  · -- RootNotRevoked
    intro st hst rk hrk rv hrv
    simp only [toKernelGovState, List.mem_map] at hrv
    rcases hrv with ⟨re, hre, rfl⟩
    dsimp only
    simp only [fRootNotRevoked, List.all_eq_true, Bool.not_eq_true'] at hrnr
    have hreNot := hrnr re hre
    have hrkInAll : rk ∈ rootHistory ++ gDoc.rootKeys.map (fun x => x.keyId) := by
      rcases List.mem_cons.mp hst with rfl | hstOld
      · simp only [toKernelGovState] at hrk
        split at hrk
        · exact List.mem_append_right _ hrk
        · cases hrk
      · rcases List.mem_map.mp hstOld with ⟨p, hpRev, rfl⟩
        have hp := List.mem_reverse.mp hpRev
        simp only [toKernelGovState] at hrk
        split at hrk
        · rcases List.mem_map.mp hrk with ⟨rkp, hrkp, rfl⟩
          exact List.mem_append_left _ (hrootsHist p hp rkp hrkp)
        · cases hrk
    intro heq
    rw [heq] at hreNot
    have hcont := contains_eq_true_iff_mem.mpr hrkInAll
    rw [hcont] at hreNot
    exact Bool.noConfusion hreNot
  · -- CoverKept
    intro hopt s hs ⟨stPrev, hprevMem, hprevCov⟩
    simp only [fCoverKept] at hck
    have hneEnf : (gDoc.signing == SigningMode.enforced) = false := by
      have hsg : gDoc.signing = SigningMode.optional := hopt
      rw [hsg]; rfl
    simp only [hneEnf, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hck
    rcases List.mem_map.mp hprevMem with ⟨p, hpRev, rfl⟩
    have hp := List.mem_reverse.mp hpRev
    have hsInCovP : s ∈ coveredIn p.2 := hprevCov.2
    have hsInHad : s ∈ hadCover := hcoverHist p hp s hsInCovP
    have hsInListed : s ∈ allListedSenders gDoc := hs
    have hc := hck s hsInListed
    rcases hc with hnotHad | hhasCovG
    · have hcont := contains_eq_true_iff_mem.mpr hsInHad
      rw [hcont] at hnotHad
      exact Bool.noConfusion hnotHad
    · refine ⟨?_, ?_⟩
      · simp only [toKernelGovState, hasCover_implies_hasRootKeys hhasCovG, ↓reduceIte]
        intro hempty
        exact hwfG.rootKeysNonEmpty (hasCover_implies_hasRootKeys hhasCovG) (List.map_eq_nil_iff.mp hempty)
      · simp only [toKernelGovState, coveredIn, List.mem_filter]
        exact ⟨hsInListed, hhasCovG⟩

/-- Global invariant threaded across `Oracle.runGovLoop`. -/
structure GovPassInvariant (st : GovPassState) : Prop where
  nonEmpty : st.standing ≠ []
  headLast : st.standing.reverse.head? = some (st.head, st.headDoc)
  validChain : ValidGovChain (st.standing.reverse.map (fun p => toKernelGovState p.1 p.2))
  rootsTracked : ∀ p ∈ st.standing, ∀ rk ∈ p.2.rootKeys, rk.keyId ∈ st.rootHistory
  coverTracked : ∀ p ∈ st.standing, ∀ s ∈ coveredIn p.2, s ∈ st.hadCover

/-- `GovPassInvariant` depends only on the chain fields (`head`, `headDoc`, `standing`, `rootHistory`, `hadCover`). -/
private theorem govPassInv_transfer {st₁ st₂ : GovPassState}
    (hinv : GovPassInvariant st₁)
    (h1 : st₂.head = st₁.head) (h2 : st₂.headDoc = st₁.headDoc)
    (h3 : st₂.standing = st₁.standing) (h4 : st₂.rootHistory = st₁.rootHistory)
    (h5 : st₂.hadCover = st₁.hadCover) : GovPassInvariant st₂ :=
  { nonEmpty := by rw [h3]; exact hinv.nonEmpty
    headLast := by rw [h1, h2, h3]; exact hinv.headLast
    validChain := by rw [h3]; exact hinv.validChain
    rootsTracked := by rw [h3, h4]; exact hinv.rootsTracked
    coverTracked := by rw [h3, h5]; exact hinv.coverTracked }

/-- Layer-2 assumptions on every passing `GOVERNANCE` body in `landed`. -/
def AllGovBodiesSound (landed : Array LandedHail) : Prop :=
  (∀ lh ∈ landed.toList, ∀ doc, lh.input.govBody = some doc → GovBodyWellFormed doc) ∧
  (∀ lh₁ ∈ landed.toList, ∀ doc₁, lh₁.input.govBody = some doc₁ →
   ∀ lh₂ ∈ landed.toList, ∀ doc₂, lh₂.input.govBody = some doc₂ →
     RawTableFaithful doc₁ doc₂)

private theorem headLast_mem {st : GovPassState} (h : st.standing.reverse.head? = some (st.head, st.headDoc)) :
    (st.head, st.headDoc) ∈ st.standing := by
  cases hr : st.standing.reverse with
  | nil => simp [hr] at h
  | cons hd tl =>
    simp only [hr, List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.mem_reverse.mp (by rw [hr]; exact List.mem_cons_self)

/--
Refinement Theorem 7 (`pass.governance` single-step invariant preservation):
Every iteration `stepGovPass` of the executable oracle preserves `GovPassInvariant`
(including `Kernel2.ValidGovChain`).
-/
theorem oracle_stepGovPass_preserves_inv
    (landed : Array LandedHail) (place : List (String × Nat))
    (stopIdx : Nat) (pin : Option PinInput)
    (hsound : AllGovBodiesSound landed)
    {st : GovPassState} (hinv : GovPassInvariant st)
    (hheadFrom : st.head ∈ landed.toList ∧ st.head.input.govBody = some st.headDoc)
    (x : Nat) :
    GovPassInvariant (stepGovPass landed place stopIdx pin st x) ∧
    let st' := stepGovPass landed place stopIdx pin st x
    st'.head ∈ landed.toList ∧ st'.head.input.govBody = some st'.headDoc := by
  unfold stepGovPass
  cases hhalt : st.halted.isSome with
  | true => simp only [↓reduceIte]; exact ⟨hinv, hheadFrom⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hx : landed[x]? with
    | none => exact ⟨hinv, hheadFrom⟩
    | some g =>
      simp only
      cases hskip : (g.input.marker != some "GOVERNANCE" || (lookupNat st.results x).isSome) with
      | true =>
        simp only [↓reduceIte]
        exact ⟨govPassInv_transfer hinv rfl rfl rfl rfl rfl, hheadFrom⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hnotpass : (g.input.verdict != OwnReading.pass) with
        | true =>
          simp only [↓reduceIte]
          exact ⟨govPassInv_transfer hinv rfl rfl rfl rfl rfl, hheadFrom⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hgb : g.input.govBody with
          | none =>
            simp only
            exact ⟨govPassInv_transfer hinv rfl rfl rfl rfl rfl, hheadFrom⟩
          | some gDoc =>
            simp only
            cases hj : judgeGovernance landed place stopIdx
                (upsertNat st.judgedGov x (govBeforeTie g.input gDoc st.head st.headDoc, st.head.atIdx))
                g gDoc st.head st.headDoc st.rootHistory st.hadCover with
            | some _ =>
              simp only
              exact ⟨govPassInv_transfer hinv rfl rfl rfl rfl rfl, hheadFrom⟩
            | none =>
              simp only
              cases hpin : (!st.headDoc.hasRootKeys && gDoc.hasRootKeys && !pinRootsOk pin gDoc.rootKeys) with
              | true =>
                simp only [↓reduceIte]
                exact ⟨govPassInv_transfer hinv rfl rfl rfl rfl rfl, hheadFrom⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hgMem : g ∈ landed.toList := by
                  by_cases hlt : x < landed.size
                  · have heq : landed[x] = g := by
                      have h1 := Array.getElem?_eq_getElem hlt
                      rw [h1] at hx
                      exact Option.some.inj hx
                    rw [← heq]
                    exact Array.getElem_mem_toList hlt
                  · have hnone : landed[x]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hlt)
                    rw [hnone] at hx; cases hx
                have hwfG := hsound.1 g hgMem gDoc hgb
                have hfaith := hsound.2 st.head hheadFrom.1 st.headDoc hheadFrom.2 g hgMem gDoc hgb
                have hheadIn := headLast_mem hinv.headLast
                have hstep := oracle_judgeGovernance_none_validStep
                  hheadIn hinv.rootsTracked hinv.coverTracked hwfG hfaith hj
                have hrev : (st.standing ++ [(g, gDoc)]).reverse = (g, gDoc) :: st.standing.reverse := by
                  simp
                have hvalid' : ValidGovChain ((st.standing ++ [(g, gDoc)]).reverse.map (fun p => toKernelGovState p.1 p.2)) := by
                  rw [hrev, List.map_cons]
                  cases hsr : st.standing.reverse with
                  | nil =>
                    have hhl := hinv.headLast
                    rw [hsr] at hhl; cases hhl
                  | cons hd tl =>
                    have hhl := hinv.headLast
                    rw [hsr] at hhl
                    simp only [List.head?_cons, Option.some.injEq] at hhl
                    subst hhl
                    have hch := hinv.validChain
                    rw [hsr, List.map_cons] at hch
                    rw [hsr, List.map_cons] at hstep
                    exact ValidGovChain.step (toKernelGovState g gDoc) hch hstep
                refine ⟨⟨?_, ?_, hvalid', ?_, ?_⟩, hgMem, hgb⟩
                · simp
                · rw [hrev]; rfl
                · intro p hp rk hrk
                  rcases List.mem_append.mp hp with hpOld | hpNew
                  · exact List.mem_append_left _ (hinv.rootsTracked p hpOld rk hrk)
                  · simp only [List.mem_singleton] at hpNew
                    subst hpNew
                    exact List.mem_append_right _ (List.mem_map.mpr ⟨rk, hrk, rfl⟩)
                · intro p hp s hs
                  rcases List.mem_append.mp hp with hpOld | hpNew
                  · exact List.mem_append_left _ (hinv.coverTracked p hpOld s hs)
                  · simp only [List.mem_singleton] at hpNew
                    subst hpNew
                    exact List.mem_append_right _ hs

private theorem runGovLoop_go_preserves_inv
    (landed : Array LandedHail) (place : List (String × Nat))
    (stopIdx : Nat) (pin : Option PinInput)
    (hsound : AllGovBodiesSound landed) :
    ∀ (fuel x : Nat) {st : GovPassState},
      GovPassInvariant st →
      (st.head ∈ landed.toList ∧ st.head.input.govBody = some st.headDoc) →
      GovPassInvariant (runGovLoop.go landed place stopIdx pin fuel x st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x st hinv _
    exact hinv
  | succ fuel ih =>
    intro x st hinv hheadFrom
    simp only [runGovLoop.go]
    by_cases hlt : x < stopIdx
    · simp only [hlt, ↓reduceIte]
      have hnext := oracle_stepGovPass_preserves_inv landed place stopIdx pin hsound hinv hheadFrom x
      exact ih (x + 1) hnext.1 hnext.2
    · simp only [hlt, ↓reduceIte]
      exact hinv

/--
Refinement Theorem 8 (`pass.governance` full-loop soundness):
Running the executable oracle's `runGovLoop` from any valid genesis state produces
a standing governing chain satisfying `Kernel2.ValidGovChain` — so EVERY Kernel 2
chain theorem (`kind` constancy, `enforced` & `rootKeys` monotonicity, permanent
revocation preservation, `root-not-revoked`, unique revocation cuts, and permanent
`cover-kept`) holds unconditionally for the executable oracle's output!
-/
theorem oracle_runGovLoop_validChain
    (landed : Array LandedHail) (place : List (String × Nat))
    (stopIdx : Nat) (pin : Option PinInput)
    (hsound : AllGovBodiesSound landed)
    {init : GovPassState} (hinv : GovPassInvariant init)
    (hheadFrom : init.head ∈ landed.toList ∧ init.head.input.govBody = some init.headDoc) :
    ValidGovChain ((runGovLoop landed place stopIdx pin init).standing.reverse.map
      (fun p => toKernelGovState p.1 p.2)) :=
  (runGovLoop_go_preserves_inv landed place stopIdx pin hsound (stopIdx - 1) 1 hinv hheadFrom).validChain

/--
Refinement Corollary 8a (`define.record-fixed` kind constancy on executable oracle):
Every standing governing hail accepted by `Oracle.runGovLoop` has the exact same `RecordKind`.
-/
theorem oracle_runGovLoop_kind_constant
    (landed : Array LandedHail) (place : List (String × Nat))
    (stopIdx : Nat) (pin : Option PinInput)
    (hsound : AllGovBodiesSound landed)
    {init : GovPassState} (hinv : GovPassInvariant init)
    (hheadFrom : init.head ∈ landed.toList ∧ init.head.input.govBody = some init.headDoc)
    {p₁ p₂ : LandedHail × GovBody}
    (h₁ : p₁ ∈ (runGovLoop landed place stopIdx pin init).standing)
    (h₂ : p₂ ∈ (runGovLoop landed place stopIdx pin init).standing) :
    p₁.2.kind = p₂.2.kind := by
  have hvc := oracle_runGovLoop_validChain landed place stopIdx pin hsound hinv hheadFrom
  have hm₁ : toKernelGovState p₁.1 p₁.2 ∈
      (runGovLoop landed place stopIdx pin init).standing.reverse.map (fun p => toKernelGovState p.1 p.2) :=
    List.mem_map.mpr ⟨p₁, List.mem_reverse.mpr h₁, rfl⟩
  have hm₂ : toKernelGovState p₂.1 p₂.2 ∈
      (runGovLoop landed place stopIdx pin init).standing.reverse.map (fun p => toKernelGovState p.1 p.2) :=
    List.mem_map.mpr ⟨p₂, List.mem_reverse.mpr h₂, rfl⟩
  exact govChain_kind_eq_head hvc _ hm₁ _ hm₂

-- ============================================================================
-- 3. Kernel 2 Ordinary Hail Cover Refinement (`pass.hails`)
-- ============================================================================

/--
Refinement Theorem 9 (`define.cover-falls` unsigned immunity on executable oracle):
Any ordinary hail with `signerWho = none` (i.e. `needsSig = false`) NEVER falls
under `Oracle.evalCoverFalls`, regardless of subsequent revocations or `SELF-GOVERNANCE` falls.
-/
theorem oracle_unsigned_never_falls
    (landed : Array LandedHail) (place : List (String × Nat))
    (standing : List (LandedHail × GovBody)) (stood : List StoodSelf)
    (before : List (Nat × (LandedHail × GovBody)))
    (lp : LandedPlain) (hunsigned : lp.signerWho = none) :
    evalCoverFalls landed place standing stood before lp =
      .ok { kind := "unsigned", signer := none, keys := [] } := by
  simp [evalCoverFalls, hunsigned]

/--
Refinement Theorem 10 (`define.signed-directly` on executable oracle):
Any `VERDICT` hail accepted by `Oracle.judgeCover` when `needsSig = true` is covered
directly by its own sender (never vouched for by a filer).
-/
theorem oracle_verdict_never_vouched
    {h : HailInput} {st : GovBody} {own : Option SelfBody}
    (hmarker : h.marker = some "VERDICT")
    (hneeds : needsSig h st = true)
    (hpass : judgeCover h st own = none) :
    (coveringKeys h st own).1 = some h.sender := by
  unfold judgeCover at hpass
  cases hlist : fSenderListed h st <;> simp only [hlist, Bool.not_false, Bool.not_true, ↓reduceIte] at hpass
  · cases hpass
  simp only [hneeds, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpass
  cases hck : coveringKeys h st own with
  | mk who cov =>
    simp only [hck] at hpass ⊢
    cases hce : cov.isEmpty with
    | true => simp only [hce, ↓reduceIte] at hpass; cases hpass
    | false =>
      simp only [hce, Bool.false_eq_true, ↓reduceIte] at hpass
      cases hns : cov.any (fun x => x.2.1.contains (namespaceOfMarker h.marker)) with
      | false => simp only [hns, Bool.not_false, ↓reduceIte] at hpass; cases hpass
      | true =>
        simp only [hns, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpass
        cases hdir : (isDirectOnly h.marker && who != some h.sender) with
        | true => simp only [hdir, ↓reduceIte] at hpass; cases hpass
        | false =>
          simp only [isDirectOnly, hmarker, beq_self_eq_true, Bool.true_and] at hdir
          have heq : (who == some h.sender) = true := by
            cases hq : (who == some h.sender) with
            | true => rfl
            | false => simp [bne, hq] at hdir
          exact beq_iff_eq.mp heq

/--
Refinement Theorem 10b (`define.vouched` two-filer ambiguity fails closed on executable oracle):
If `h.sender` is a bot without its own signing key in `st`, and two distinct listed filers
`f₁ ≠ f₂` of its team both verify active signatures on `h` in `h`'s namespace, then
`Oracle.coveringKeys` returns `(none, [])` (and `Oracle.judgeCover` refuses it with `h-signature-required`).
-/
theorem oracle_vouch_two_filers_void
    {h : HailInput} {st : GovBody} {own : Option SelfBody}
    {b : BotEntry} {t : TeamEntry} {f₁ f₂ : Address}
    (hb : st.findBot h.sender = some b) (hnosig : b.signingKey = none)
    (ht : st.findTeam (teamPrefixOf h.sender) = some t)
    (hf₁ : f₁ ∈ t.filers) (hf₂ : f₂ ∈ t.filers) (hne : f₁ ≠ f₂)
    (hk₁ : ((activeKeys f₁ st none).filter fun (_, (_, kv)) => h.signedWith kv.fullKey (nsToStr (namespaceOfMarker h.marker))) ≠ [])
    (hk₂ : ((activeKeys f₂ st none).filter fun (_, (_, kv)) => h.signedWith kv.fullKey (nsToStr (namespaceOfMarker h.marker))) ≠ []) :
    coveringKeys h st own = (none, []) := by
  simp only [coveringKeys, hb, hnosig, ht, Option.isNone_none, ↓reduceIte]
  rw [vouchSelect_two_distinct_void hf₁ hf₂ hne hk₁ hk₂]

/--
Refinement Theorem 10c (`define.vouched` unique-filer soundness on executable oracle):
Whenever `Oracle.coveringKeys` vouches for a bot without a signing key via `(some f, ks)`,
`f` is a listed filer of its team, `ks ≠ []`, and NO second listed filer signed `h`.
-/
theorem oracle_vouch_unique_listed_filer_sound
    {h : HailInput} {st : GovBody} {own : Option SelfBody}
    {b : BotEntry} {t : TeamEntry} {f : Address} {ks : ActiveKeyMap}
    (hb : st.findBot h.sender = some b) (hnosig : b.signingKey = none)
    (ht : st.findTeam (teamPrefixOf h.sender) = some t)
    (hcov : coveringKeys h st own = (some f, ks)) :
    f ∈ t.filers ∧ ks ≠ [] ∧
    ∀ g ∈ t.filers, g ≠ f →
      ((activeKeys g st none).filter fun (_, (_, kv)) => h.signedWith kv.fullKey (nsToStr (namespaceOfMarker h.marker))) = [] := by
  simp only [coveringKeys, hb, hnosig, ht, Option.isNone_none, ↓reduceIte] at hcov
  cases hvs : vouchSelect t.filers (fun f =>
      (activeKeys f st none).filter fun (_, (_, kv)) => h.signedWith kv.fullKey (nsToStr (namespaceOfMarker h.marker))) with
  | none => simp [hvs] at hcov
  | some p =>
    simp only [hvs, Prod.mk.injEq, Option.some.injEq] at hcov
    rcases p with ⟨pf, pks⟩
    rcases hcov with ⟨rfl, rfl⟩
    rcases vouchSelect_sound hvs with ⟨hmem, _, hne, huniq⟩
    exact ⟨hmem, hne, huniq⟩

-- ============================================================================
-- 4. Kernel 3 Matters & `define.grant-in-force` Refinement (`pass.matters`)
-- ============================================================================

/-- Project an executable `Oracle.MatterRec` into `Kernel3.MatterState`. -/
def matterRecToKernelState (m : MatterRec) : MatterState :=
  { name := m.name
    shortName := takeRight 6 m.id
    title := m.title
    team := m.team
    parent := m.parent.bind parseHailRef
    serves := m.serves.filterMap parseHailRef
    tags := m.tags
    isOpen := m.status == "open"
    everClosed := m.closed }

/-- Project `Oracle`'s list of matters into `Kernel3.MatterStore`. -/
def toKernelMatterStore (ms : List MatterRec) : MatterStore :=
  fun ref => (lookupMatter ms (ref.id ++ " " ++ ref.hash)).map matterRecToKernelState

/--
Refinement Theorem 11 (`define.grant-in-force` exact equality):
`Oracle.grantInForce` agrees identically with `Kernel3.grantInForce` on every grant.
-/
theorem oracle_grantInForce_none_eq_kernel3 (ms : List MatterRec) :
    Oracle.grantInForce ms none = Kernel3.grantInForce (toKernelMatterStore ms) none := rfl

theorem oracle_grantInForce_some_eq_kernel3 (ms : List MatterRec) (r : HailRef) :
    Oracle.grantInForce ms (some (r.id ++ " " ++ r.hash)) =
      Kernel3.grantInForce (toKernelMatterStore ms) (some r) := by
  cases hlu : lookupMatter ms (r.id ++ " " ++ r.hash) with
  | none =>
    simp only [Oracle.grantInForce, Kernel3.grantInForce, toKernelMatterStore, hlu, Option.map_none]
  | some m =>
    simp only [Oracle.grantInForce, Kernel3.grantInForce, toKernelMatterStore, hlu, Option.map_some, matterRecToKernelState]

/--
Refinement Theorem 12 (`define.matters-there` absent-matter no-op on executable oracle):
Applying an update hail for a matter not present in `ms` leaves `ms` completely unchanged.
-/
theorem oracle_applyMatterDoes_absent_noop
    (ms : List MatterRec) (lh : LandedHail) (st : GovBody) (recordId named : String)
    (hm : lh.input.matter = some named)
    (habsent : ∀ loc, localMatterRef recordId named = some loc → lookupMatter ms loc = none) :
    applyMatterDoes ms lh st recordId = ms := by
  simp only [applyMatterDoes, hm]
  cases hloc : localMatterRef recordId named with
  | none => rfl
  | some loc =>
    have hnone := habsent loc hloc
    simp only [hnone, Option.isNone_none, ↓reduceIte]

private theorem lookupMatter_update_same (ms : List MatterRec) (ref : String) (f : MatterRec → MatterRec)
    (hf : ∀ m, (f m).ref = m.ref) :
    ∀ m, lookupMatter ms ref = some m → lookupMatter (updateMatterInList ms ref f) ref = some (f m) := by
  induction ms with
  | nil => intro m h; simp [lookupMatter] at h
  | cons a rest ih =>
    intro m h
    simp only [lookupMatter, updateMatterInList, List.map_cons, List.find?_cons] at h ⊢
    cases ha : (a.ref == ref) with
    | true =>
      simp only [ha, Option.some.injEq] at h
      subst h
      have hfa : ((f a).ref == ref) = true := by rw [hf a]; exact ha
      simp only [↓reduceIte, hfa]
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih m h

private theorem lookupMatter_update_ne (ms : List MatterRec) (ref k : String) (f : MatterRec → MatterRec)
    (hne : k ≠ ref) (hf : ∀ m, (f m).ref = m.ref) :
    lookupMatter (updateMatterInList ms ref f) k = lookupMatter ms k := by
  induction ms with
  | nil => rfl
  | cons a rest ih =>
    simp only [lookupMatter, updateMatterInList, List.map_cons, List.find?_cons]
    cases ha : (a.ref == ref) with
    | true =>
      have href : a.ref = ref := beq_iff_eq.mp ha
      have hne_a : (a.ref == k) = false := beq_false_of_ne (fun heq => hne (heq.symm.trans href))
      have hne_fa : ((f a).ref == k) = false := by rw [hf a]; exact hne_a
      simp only [↓reduceIte, hne_a, hne_fa]
      exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hak : (a.ref == k) with
      | true => rfl
      | false => exact ih

private theorem lookupMatter_append_left (ms : List MatterRec) (extra : List MatterRec)
    (k : String) (m : MatterRec) (h : lookupMatter ms k = some m) :
    lookupMatter (ms ++ extra) k = some m := by
  induction ms with
  | nil => simp [lookupMatter] at h
  | cons a rest ih =>
    simp only [lookupMatter, List.cons_append, List.find?_cons] at h ⊢
    cases ha : (a.ref == k) with
    | true => simpa [ha] using h
    | false =>
      simp only [ha] at h ⊢
      exact ih h

/--
Refinement Theorem 13 (`define.matter-does` & `define.grant-in-force` monotonicity on executable oracle):
For any matter `m` present in `ms` (`lookupMatter ms k = some m`), ANY `applyMatterDoes` step
preserves existence, grows `tags` and `serves` monotonically, and preserves `closed = true` forever!
-/
theorem oracle_applyMatterDoes_monotone
    (ms : List MatterRec) (lh : LandedHail) (st : GovBody) (recordId k : String) (m : MatterRec)
    (hm : lookupMatter ms k = some m) :
    ∃ m', lookupMatter (applyMatterDoes ms lh st recordId) k = some m' ∧
      (∀ t ∈ m.tags, t ∈ m'.tags) ∧
      (∀ s ∈ m.serves, s ∈ m'.serves) ∧
      (m.closed = true → m'.closed = true) := by
  simp only [applyMatterDoes]
  cases hmat : lh.input.matter with
  | none =>
    cases hmn : lh.input.matterName.isSome with
    | true =>
      simp only [↓reduceIte]
      exact ⟨m, lookupMatter_append_left ms _ k m hm, fun _ h => h, fun _ h => h, fun h => h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨m, hm, fun _ h => h, fun _ h => h, fun h => h⟩
  | some named =>
    cases hloc : localMatterRef recordId named with
    | none =>
      simp only [hloc]
      exact ⟨m, hm, fun _ h => h, fun _ h => h, fun h => h⟩
    | some loc =>
      simp only [hloc]
      cases hnone : (lookupMatter ms loc).isNone with
      | true =>
        simp only [↓reduceIte]
        exact ⟨m, hm, fun _ h => h, fun _ h => h, fun h => h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let upd : MatterRec → MatterRec := fun x =>
          { ref := x.ref
            id := x.id
            sha256 := x.sha256
            name := lh.input.matterName.getD x.name
            title := lh.input.matterTitle.getD x.title
            team := x.team
            parent := if lh.input.matterParent.isSome then saidMatterParent lh.input else x.parent
            serves := x.serves ++ (dedupStrings lh.input.matterServes).filter (fun v => !x.serves.contains v)
            tags := x.tags ++ (dedupStrings lh.input.matterTags).filter (fun v => !x.tags.contains v)
            status := lh.input.matterStatus.getD x.status
            closed := x.closed || (lh.input.matterStatus == some "closed") }
        by_cases heq : k = loc
        · subst heq
          refine ⟨upd m, lookupMatter_update_same ms k upd (fun _ => rfl) m hm, ?_, ?_, ?_⟩
          · intro t ht; exact List.mem_append_left _ ht
          · intro s hs; exact List.mem_append_left _ hs
          · intro hc; simp [upd, hc]
        · refine ⟨m, ?_, fun _ h => h, fun _ h => h, fun h => h⟩
          exact (lookupMatter_update_ne ms loc k upd heq (fun _ => rfl)).trans hm

/--
Refinement Theorem 14 (`define.grant-in-force` permanent expiry on executable oracle):
Once a matter `k` has `closed = true` in `ms`, for ANY subsequent sequence of
`applyMatterDoes` steps (even hails that reopen `k` with `matter-status: open`!),
`Oracle.grantInForce` for `some k` stays `false` forever.
-/
theorem oracle_grant_never_revives_after_close
    (steps : List (LandedHail × GovBody)) (recordId k : String) :
    ∀ (ms : List MatterRec) (m : MatterRec),
      lookupMatter ms k = some m →
      m.closed = true →
      Oracle.grantInForce
        (steps.foldl (fun acc p => applyMatterDoes acc p.1 p.2 recordId) ms)
        (some k) = false := by
  induction steps with
  | nil =>
    intro ms m hm hcl
    simp [Oracle.grantInForce, hm, hcl]
  | cons step rest ih =>
    intro ms m hm hcl
    simp only [List.foldl_cons]
    rcases oracle_applyMatterDoes_monotone ms step.1 step.2 recordId k m hm with
      ⟨m', hm', _, _, hcl'⟩
    exact ih (applyMatterDoes ms step.1 step.2 recordId) m' hm' (hcl' hcl)

-- ============================================================================
-- 5. Constructive Non-Vacuity Witnesses (kernel-checked, zero `native_decide`)
-- ============================================================================

private def mkTestGov (kind : RecordKind) (signing : SigningMode) (hasRoots : Bool)
    (rootHolder : Option String) (rootKeys : List KeyVal)
    (people : List PersonEntry) (teams : List TeamEntry := []) : GovBody :=
  { kind := kind
    signing := signing
    hasRootKeys := hasRoots
    rootHolder := rootHolder
    rootKeys := rootKeys
    people := people
    bots := []
    teams := teams
    retiredPeople := []
    retiredIdentities := []
    retiredKeys := []
    revokedKeys := [] }

private def mkTestHail (path sha : String) (verdict : OwnReading) (rid : Option String)
    (marker : Option String) (sender : String)
    (re after sup : List String)
    (blocks : List VerifiedBlock := [])
    (govBody : Option GovBody := none)
    (matter matterName matterTitle matterTeam matterParent : Option String := none)
    (matterServes matterTags : List String := [])
    (matterStatus : Option String := none) : HailInput :=
  { path := path
    sha256 := sha
    verdict := verdict
    readableId := rid
    marker := marker
    sender := sender
    re := re
    after := after
    supersedes := sup
    blocks := blocks
    govBody := govBody
    selfBody := none
    matter := matter
    matterName := matterName
    matterTitle := matterTitle
    matterTeam := matterTeam
    matterParent := matterParent
    matterServes := matterServes
    matterTags := matterTags
    matterStatus := matterStatus }

private def aliceOwner : PersonEntry :=
  { name := "alice", role := some "owner", standing := none,
    teams := ["core"], matters := none, firstKey := none, grants := [] }

private def bobWithUntilGrant (matterRef : String) : PersonEntry :=
  { name := "bob", role := none, standing := none,
    teams := ["core"], matters := none, firstKey := none,
    grants := [{ act := "matter.triage", inTeams := some ["core"], untilMatter := some matterRef }] }

private def coreTeam : TeamEntry :=
  { name := "core", filers := [], principal := none, isAudit := false }

private def rootKey1 : KeyVal :=
  { text := "ssh-ed25519 AAAA_ROOT_1", keyId := "ssh-ed25519 01", fullKey := "ssh-ed25519 01" }

/--
Non-Vacuity Witness 1 (Kernel 1 + `Oracle.replay` — `define.lands-once` & `define.later-version`):
A duplicate-id file under `events/governance/` with `verdict = notJudged "h-rules-version"`
is marked void (`h-id-duplicate-path`, `lands-once`) and does NOT stop reading.
Proves both the `Kernel1` hypotheses (`DistinctKeys`, `holdsId`, `isDuplicate`) and
end-to-end `Oracle.replay` execution are non-vacuous.
-/
theorem witness_kernel1_duplicate_isolated :
    let g1Doc := mkTestGov .personal .optional false none [] [aliceOwner]
    let g1 := mkTestHail "events/governance/0001.txt" "h01" .pass (some "20261210T100000Z-aaaaaa")
                (some "GOVERNANCE") "person.alice" ["none"] ["none"] [] [] (some g1Doc)
    let dup := mkTestHail "events/governance/0002.txt" "h02" (.notJudged "h-rules-version")
                 (some "20261210T100000Z-aaaaaa") (some "GOVERNANCE") "person.alice"
                 ["none"] ["none"] []
    let recIn : RecordInput := { complete := true, pin := none, commits := [{ adds := [g1] }, { adds := [dup] }] }
    let f1 := toLandedFile 0 g1
    let f2 := toLandedFile 1 dup
    DistinctKeys [f1, f2] ∧
    holdsId [f1, f2] f1 ∧
    isDuplicate [f1, f2] f2 ∧
    ¬ isStopFile [f1, f2] f2 ∧
    (match replay recIn with
     | .read "h01" "20261210T100000Z-aaaaaa" [r1, r2] _ _ _ _ _ _ _ _ _ _ =>
       r1.result == "stands" && r2.result == "void" &&
       r2.code == some "h-id-duplicate-path" && r2.fact == some "lands-once"
     | _ => false) = true := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro a ha b hb hci hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [toLandedFile]
  · refine ⟨List.mem_cons_self, "20261210T100000Z-aaaaaa", rfl, ?_⟩
    intro g hg _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> decide
  · refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, "20261210T100000Z-aaaaaa", rfl, _, List.mem_cons_self, rfl, ?_⟩
    decide
  · intro hstop
    apply duplicate_never_stops _ hstop
    refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, "20261210T100000Z-aaaaaa", rfl, _, List.mem_cons_self, rfl, ?_⟩
    decide

/--
Non-Vacuity Witness 2 (Kernel 2 + `Oracle.replay` — `ValidGovChain` & root-key transition):
Genesis starts optional without root keys; second `GOVERNANCE` hail transitions to enforced
signing with root key proof-of-possession. Proves `Kernel2.ValidGovChain` is inhabited and
`Oracle.replay` advances the head cleanly.
-/
theorem witness_kernel2_govChain_live :
    let g1Doc := mkTestGov .personal .optional false none [] [aliceOwner]
    let g2Doc := mkTestGov .personal .enforced true (some "person.alice") [rootKey1] [aliceOwner]
    let g1 := mkTestHail "events/governance/0001.txt" "h01" .pass (some "20261210T100000Z-aaaaaa")
                (some "GOVERNANCE") "person.alice" ["none"] ["none"] [] [] (some g1Doc)
    let g2 := mkTestHail "events/governance/0002.txt" "h02" .pass (some "20261210T100100Z-bbbbbb")
                (some "GOVERNANCE") "person.alice" ["none"] ["20261210T100000Z-aaaaaa h01"]
                ["20261210T100000Z-aaaaaa h01"]
                [{ fullKey := "ssh-ed25519 01", ns := "hail-governance" }] (some g2Doc)
    let recIn : RecordInput := { complete := true, pin := none, commits := [{ adds := [g1] }, { adds := [g2] }] }
    let lh1 : LandedHail := { atIdx := 0, commitIdx := 0, spent := false, input := g1 }
    let lh2 : LandedHail := { atIdx := 1, commitIdx := 1, spent := false, input := g2 }
    ValidGovChain [toKernelGovState lh2 g2Doc, toKernelGovState lh1 g1Doc] ∧
    (match replay recIn with
     | .read "h01" "20261210T100100Z-bbbbbb" [r1, r2] _ _ _ _ _ _ _ _ _ _ =>
       r1.result == "stands" && r2.result == "stands"
     | _ => false) = true := by
  dsimp only
  refine ⟨?_, rfl⟩
  have hgen : ValidGovChain [toKernelGovState
      { atIdx := 0, commitIdx := 0, spent := false,
        input := mkTestHail "events/governance/0001.txt" "h01" .pass (some "20261210T100000Z-aaaaaa")
          (some "GOVERNANCE") "person.alice" ["none"] ["none"] [] []
          (some (mkTestGov .personal .optional false none [] [aliceOwner])) }
      (mkTestGov .personal .optional false none [] [aliceOwner])] := by
    apply ValidGovChain.genesis
    · intro _ h; cases h
    · intro _ h; cases h
  apply ValidGovChain.step _ hgen
  refine ⟨List.mem_cons_self, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, fun _ => rfl, fun _ => by simp [toKernelGovState, mkTestGov]⟩
  · exact ⟨fun _ h => by simp [toKernelGovState, mkTestGov] at h,
           fun _ h => by simp [toKernelGovState, mkTestGov] at h,
           fun _ h => by simp [toKernelGovState, mkTestGov] at h,
           fun _ h => by simp [toKernelGovState, mkTestGov] at h⟩
  · intro _ h; simp [toKernelGovState, mkTestGov] at h
  · intro _ _ _ _ _ h; simp [toKernelGovState, mkTestGov] at h
  · intro h; simp [toKernelGovState, mkTestGov] at h

/--
Non-Vacuity Witness 3 (Kernel 3 + `Oracle.replay` — `define.grant-in-force` permanent expiry):
In an org record, `alice` opens matter `m1`, closes `m1`, and reopens `m1`.
Then `bob` (holding a `matter.triage` grant with `until = m1`) tries to retarget `m1`'s title.
`Oracle.replay` voids `bob`'s hail with `h-grant-ended` (`matter-act-in-force`), proving
reopening a closed matter never revives an `until` grant!
-/
theorem witness_kernel3_reopen_grant_dead :
    let m1Ref := "20261210T100100Z-mmmmmm hm1"
    let gDoc := mkTestGov .org .optional false none [] [aliceOwner, bobWithUntilGrant m1Ref] [coreTeam]
    let g1 := mkTestHail "events/governance/0001.txt" "hg1" .pass (some "20261210T100000Z-gggggg")
                (some "GOVERNANCE") "person.alice" ["none"] ["none"] [] [] (some gDoc)
    let hOpen := mkTestHail "events/0002.txt" "hm1" .pass (some "20261210T100100Z-mmmmmm")
                   (some "INFORMATION") "person.alice" ["none"] ["20261210T100000Z-gggggg hg1"] [] [] none
                   none (some "alpha") (some "Alpha work") (some "core") none [] [] none
    let hClose := mkTestHail "events/0003.txt" "hm2" .pass (some "20261210T100200Z-cccccc")
                    (some "INFORMATION") "person.alice" ["none"] [m1Ref] [] [] none
                    (some m1Ref) none none none none [] [] (some "closed")
    let hReopen := mkTestHail "events/0004.txt" "hm3" .pass (some "20261210T100300Z-rrrrrr")
                     (some "INFORMATION") "person.alice" ["none"] ["20261210T100200Z-cccccc hm2"] [] [] none
                     (some m1Ref) none none none none [] [] (some "open")
    let hBob := mkTestHail "events/0005.txt" "hm4" .pass (some "20261210T100400Z-bbbbbb")
                  (some "INFORMATION") "person.bob" ["none"] ["20261210T100300Z-rrrrrr hm3"] [] [] none
                  (some m1Ref) none (some "Hijacked title") none none [] [] none
    let recIn : RecordInput :=
      { complete := true, pin := none,
        commits := [{ adds := [g1] }, { adds := [hOpen] }, { adds := [hClose] }, { adds := [hReopen] }, { adds := [hBob] }] }
    (match replay recIn with
     | .read "hg1" "20261210T100000Z-gggggg" [r0, r1, r2, r3, r4] _ _ [m] _ _ _ _ _ _ _ =>
       r0.result == "stands" && r1.result == "stands" &&
       r2.result == "stands" && r3.result == "stands" &&
       r4.result == "void" && r4.code == some "h-grant-ended" &&
       r4.fact == some "matter-act-in-force" &&
       m.title == "Alpha work" && m.status == "open"
     | _ => false) = true := rfl

/--
Non-Vacuity Witness 4 (Kernel 3 + `Oracle.replay` — `define.matter-no-cycle`):
`m2` has parent `m1`; a hail trying to make `m1` serve `m2` is refused with
`h-matter-cycle` (`matter-no-cycle`), leaving `m1.serves = []` and the DAG acyclic.
-/
theorem witness_kernel3_cycle_refused :
    let m1Ref := "20261210T100100Z-m11111 hm1"
    let m2Ref := "20261210T100200Z-m22222 hm2"
    let gDoc := mkTestGov .personal .optional false none [] [aliceOwner]
    let g1 := mkTestHail "events/governance/0001.txt" "hg1" .pass (some "20261210T100000Z-gggggg")
                (some "GOVERNANCE") "person.alice" ["none"] ["none"] [] [] (some gDoc)
    let hM1 := mkTestHail "events/0002.txt" "hm1" .pass (some "20261210T100100Z-m11111")
                 (some "INFORMATION") "person.alice" ["none"] ["20261210T100000Z-gggggg hg1"] [] [] none
                 none (some "m1") (some "Matter 1") none none [] [] none
    let hM2 := mkTestHail "events/0003.txt" "hm2" .pass (some "20261210T100200Z-m22222")
                 (some "INFORMATION") "person.alice" ["none"] [m1Ref] [] [] none
                 none (some "m2") (some "Matter 2") none (some m1Ref) [] [] none
    let hCyc := mkTestHail "events/0004.txt" "hm3" .pass (some "20261210T100300Z-cccccc")
                  (some "INFORMATION") "person.alice" ["none"] [m2Ref] [] [] none
                  (some m1Ref) none none none none [m2Ref] [] none
    let recIn : RecordInput :=
      { complete := true, pin := none,
        commits := [{ adds := [g1] }, { adds := [hM1] }, { adds := [hM2] }, { adds := [hCyc] }] }
    (match replay recIn with
     | .read "hg1" "20261210T100000Z-gggggg" [r0, r1, r2, r3] _ _ [m1, m2] _ _ _ _ _ _ _ =>
       r0.result == "stands" && r1.result == "stands" && r2.result == "stands" &&
       r3.result == "void" && r3.code == some "h-matter-cycle" && r3.fact == some "matter-no-cycle" &&
       m1.serves == [] && m2.parent == some m1Ref
     | _ => false) = true := rfl

-- ============================================================================
-- 6. Kernel 4 Refinement (`pass.asks`: Decision Claim/Lapse & Constructive Witnesses)
-- ============================================================================

/--
Refinement Theorem 15 (`define.claim-open` on executable oracle):
In `Oracle.isDecUsable`, any decision already claimed (`d.claim = some w`) is unusable —
so both `fClaimOpen` and `fExpireOpen` (on that decision) return `false`.
-/
theorem oracle_claimed_decision_unusable
    {s : AskReplayState} {ref w : String} {d : DecRec}
    (hd : lookupAssoc s.decs ref = some d) (hcl : d.claim = some w) :
    isDecUsable s ref = false := by
  unfold isDecUsable
  rw [hd]
  cases ha : lookupAssoc s.asks d.ask <;> simp [ha, hcl]

/--
Refinement Theorem 16 (`define.expires` on executable oracle):
In `Oracle.isDecUsable`, any lapsed decision (`d.lapsed = true`) is unusable.
-/
theorem oracle_lapsed_decision_unusable
    {s : AskReplayState} {ref : String} {d : DecRec}
    (hd : lookupAssoc s.decs ref = some d) (hlap : d.lapsed = true) :
    isDecUsable s ref = false := by
  unfold isDecUsable
  rw [hd]
  cases ha : lookupAssoc s.asks d.ask <;> simp [ha, hlap]

/--
Refinement Theorem 17 (`define.decision-open` expiry & withdrawal finality on executable oracle):
If an ask has `state = "expired"` or `state = "withdrawn"`, `Oracle.fDecisionOpen` returns `false`.
-/
theorem oracle_closed_terminal_ask_rejects_decision
    {h : HailInput} {s : AskReplayState} {ref : String} {a : AskRec}
    (hre : h.re.head? = some ref) (ha : lookupAssoc s.asks ref = some a)
    (hterm : a.state = "expired" ∨ a.state = "withdrawn") :
    fDecisionOpen h s = false := by
  rcases hterm with he | hw
  · simp [fDecisionOpen, hre, ha, he]
  · simp [fDecisionOpen, hre, ha, hw]

private theorem mem_insertBy {α : Type} (lt : α → α → Bool) (x : α) (xs : List α) :
    ∀ a, a ∈ xs → a ∈ insertBy lt x xs := by
  induction xs with
  | nil => intro _ h; exact nomatch h
  | cons y ys ih =>
    intro a ha
    unfold insertBy
    split
    · exact List.mem_cons_of_mem x ha
    · rcases List.mem_cons.mp ha with rfl | hys
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (ih a hys)

private theorem mem_insertBy_self {α : Type} (lt : α → α → Bool) (x : α) (xs : List α) :
    x ∈ insertBy lt x xs := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons y ys ih =>
    unfold insertBy
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y ih

private theorem mem_sortBy {α : Type} (lt : α → α → Bool) (xs : List α) :
    ∀ a, a ∈ xs → a ∈ sortBy lt xs := by
  induction xs with
  | nil => intro _ h; exact nomatch h
  | cons y ys ih =>
    intro a ha
    simp only [sortBy]
    rcases List.mem_cons.mp ha with rfl | hys
    · exact mem_insertBy_self lt a (sortBy lt ys)
    · exact mem_insertBy lt y (sortBy lt ys) a (ih a hys)

/--
Refinement Theorem 18 (`define.close-tie` rival detection on executable oracle):
Whenever `tinfo` contains an entry for `x` with `(rule, m)` and a distinct entry `(y, ys)`
(`y ≠ x`) containing some `(r', o)` with `Kernel4.clash m o = true`, the executable
`Oracle.closeRival tinfo rule x` MUST return `some _` (never `none`).
-/
theorem oracle_closeRival_some_of_clash
    {tinfo : List (Nat × List (String × CloseThing))}
    {rule : String} {x y : Nat}
    {xs ys : List (String × CloseThing)}
    {m o : CloseThing} {r' : String}
    (hx : lookupNat tinfo x = some xs)
    (hy : (y, ys) ∈ tinfo) (hne : y ≠ x)
    (hm : (rule, m) ∈ xs) (ho : (r', o) ∈ ys)
    (hcl : Kernel4.clash m o = true) :
    (closeRival tinfo rule x).isSome = true := by
  unfold closeRival
  rw [hx]
  simp only [Option.getD_some]
  have hySorted : (y, ys) ∈ sortBy (fun a b => a.1 < b.1) tinfo := mem_sortBy _ tinfo (y, ys) hy
  have hmInMine : m ∈ xs.filterMap (fun (r, th) => if r == rule then some th else none) := by
    rw [List.mem_filterMap]
    exact ⟨(rule, m), hm, by simp⟩
  have hpred : (y != x && (xs.filterMap (fun (r, th) => if r == rule then some th else none)).any
      (fun m' => ys.any (fun (_, o') => Kernel4.clash m' o'))) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
    exact ⟨hne, m, hmInMine, (r', o), ho, hcl⟩
  cases hf : (sortBy (fun a b => a.1 < b.1) tinfo).find?
      (fun (y', others) => y' != x && (xs.filterMap (fun (r, th) => if r == rule then some th else none)).any
        (fun m' => others.any (fun (_, o') => Kernel4.clash m' o'))) with
  | some _ => rfl
  | none =>
    have hnone := List.find?_eq_none.mp hf (y, ys) hySorted
    exact absurd hpred hnone

/--
Refinement Theorem 19 (`define.start-room` exact cap check on executable oracle):
`Oracle.fStartRoom h st s = true` iff the bot's current running session count is strictly
below its configured session cap (default 1 when unlisted).
-/
theorem oracle_fStartRoom_iff_lt_cap
    (h : HailInput) (st : GovBody) (s : AskReplayState) :
    fStartRoom h st s = true ↔
      ((lookupAssoc s.run (h.bot.getD "")).getD []).length <
        (match st.findBot (h.bot.getD "") with | some b => b.sessions | none => 1) := by
  simp only [fStartRoom, decide_eq_true_eq]
  exact Iff.rfl

/--
Refinement Corollary 19b (`define.start-room` fail-closed at or above cap on executable oracle):
Once a bot's running sessions reach or exceed its configured cap, `Oracle.fStartRoom` returns `false`.
-/
theorem oracle_fStartRoom_false_at_cap
    {h : HailInput} {st : GovBody} {s : AskReplayState} {b : BotEntry}
    (hb : st.findBot (h.bot.getD "") = some b)
    (hfull : b.sessions ≤ ((lookupAssoc s.run (h.bot.getD "")).getD []).length) :
    fStartRoom h st s = false := by
  simp only [fStartRoom, hb, decide_eq_false_iff_not]
  omega

/--
Non-Vacuity Witness 5 (`amendment-filers-and-cap` + `Oracle.replay` — two listed filers void, one stands):
Team `core` lists two filers `core.f1` and `core.f2` with signing keys; `core.worker` has no signing key.
- A hail of `core.worker` signed by BOTH `core.f1` and `core.f2` is VOID (`h-signature-required`, `covered`).
- A hail of `core.worker` signed by `core.f1` alone STANDS as `vouched` by `core.f1`.
-/
theorem witness_amendment_two_filers_void :
    let fk1 : KeyWithNs := { key := { text := "ssh-ed25519 F1", keyId := "ssh-ed25519 f1", fullKey := "ssh-ed25519 f1" }, namespaces := [.hail] }
    let fk2 : KeyWithNs := { key := { text := "ssh-ed25519 F2", keyId := "ssh-ed25519 f2", fullKey := "ssh-ed25519 f2" }, namespaces := [.hail] }
    let bF1 : BotEntry := { addr := "core.f1", answeredBy := "person.alice", signingKey := some fk1, grants := [] }
    let bF2 : BotEntry := { addr := "core.f2", answeredBy := "person.alice", signingKey := some fk2, grants := [] }
    let bW  : BotEntry := { addr := "core.worker", answeredBy := "person.alice", signingKey := none, grants := [] }
    let tCore : TeamEntry := { name := "core", filers := ["core.f1", "core.f2"], principal := none, isAudit := false }
    let gDoc : GovBody :=
      { kind := .org, signing := .enforced, hasRootKeys := true, rootHolder := some "person.alice",
        rootKeys := [rootKey1], people := [aliceOwner], bots := [bF1, bF2, bW], teams := [tCore],
        retiredPeople := [], retiredIdentities := [], retiredKeys := [], revokedKeys := [] }
    let g1 := mkTestHail "events/governance/0001.txt" "hg1" .pass (some "20261210T100000Z-gggggg")
                (some "GOVERNANCE") "person.alice" ["none"] ["none"] []
                [{ fullKey := "ssh-ed25519 01", ns := "hail-governance" }] (some gDoc)
    let hTwo := mkTestHail "events/0002.txt" "h22" .pass (some "20261210T100100Z-t22222")
                  (some "INFORMATION") "core.worker" ["none"] ["20261210T100000Z-gggggg hg1"] []
                  [{ fullKey := "ssh-ed25519 f1", ns := "hail" }, { fullKey := "ssh-ed25519 f2", ns := "hail" }]
    let hOne := mkTestHail "events/0003.txt" "h11" .pass (some "20261210T100200Z-t11111")
                  (some "INFORMATION") "core.worker" ["none"] ["20261210T100000Z-gggggg hg1"] []
                  [{ fullKey := "ssh-ed25519 f1", ns := "hail" }]
    let recIn : RecordInput :=
      { complete := true, pin := none, commits := [{ adds := [g1] }, { adds := [hTwo] }, { adds := [hOne] }] }
    (match replay recIn with
     | .read _ _ [r0, rTwo, rOne] _ _ _ _ _ _ _ _ _ _ =>
       r0.result == "stands" &&
       rTwo.result == "void" && rTwo.code == some "h-signature-required" && rTwo.fact == some "covered" &&
       rOne.result == "stands" && rOne.cover == some "vouched" && rOne.signer == some "core.f1"
     | _ => false) = true := rfl

/--
Non-Vacuity Witness 6 (Kernel 4 + `Oracle.replay` — one-use `WILCO` exclusivity):
`bot1` asks `owner` for a decision; `alice` answers `yes` (`scope=once`); `bot1`'s first `WILCO`
claims it and stands; `bot1`'s second `WILCO` is VOID with `h-claim-spent` (`claim-open`).
-/
theorem witness_kernel4_wilco_exclusive :
    let b1 : BotEntry := { addr := "core.bot1", answeredBy := "person.alice", signingKey := none, grants := [] }
    let gDoc : GovBody :=
      { kind := .personal, signing := .optional, hasRootKeys := false, rootHolder := none,
        rootKeys := [], people := [aliceOwner], bots := [b1], teams := [],
        retiredPeople := [], retiredIdentities := [], retiredKeys := [], revokedKeys := [] }
    let g1 := mkTestHail "events/governance/0001.txt" "hg1" .pass (some "20261210T100000Z-gggggg")
                (some "GOVERNANCE") "person.alice" ["none"] ["none"] [] [] (some gDoc)
    let askRef := "20261210T100100Z-aaaaaa ha1"
    let decRef := "20261210T100200Z-dddddd hd1"
    let hAsk := { mkTestHail "events/0002.txt" "ha1" .pass (some "20261210T100100Z-aaaaaa")
                    (some "QUESTION") "core.bot1" ["none"] ["20261210T100000Z-gggggg hg1"] [] with
                  toRaw := some "owner", hasKind := true, kind := some "decide" }
    let hDec := { mkTestHail "events/0003.txt" "hd1" .pass (some "20261210T100200Z-dddddd")
                    (some "DECISION") "person.alice" [askRef] [askRef] [] with
                  toRaw := some "core.bot1", answer := some "yes", scope := some "once" }
    let hW1  := { mkTestHail "events/0004.txt" "hw1" .pass (some "20261210T100300Z-w11111")
                    (some "WILCO") "core.bot1" [decRef] [decRef] [] with
                  toRaw := some "person.alice" }
    let hW2  := { mkTestHail "events/0005.txt" "hw2" .pass (some "20261210T100400Z-w22222")
                    (some "WILCO") "core.bot1" [decRef] ["20261210T100300Z-w11111 hw1"] [] with
                  toRaw := some "person.alice" }
    let recIn : RecordInput :=
      { complete := true, pin := none,
        commits := [{ adds := [g1] }, { adds := [hAsk] }, { adds := [hDec] }, { adds := [hW1] }, { adds := [hW2] }] }
    (match replay recIn with
     | .read _ _ [r0, rA, rD, rW1, rW2] _ _ _ [aRow] _ _ _ _ _ _ =>
       r0.result == "stands" && rA.result == "stands" && rD.result == "stands" &&
       rW1.result == "stands" &&
       rW2.result == "void" && rW2.code == some "h-claim-spent" && rW2.fact == some "claim-open" &&
       aRow.state == "closed" && aRow.claim == some "20261210T100300Z-w11111 hw1"
     | _ => false) = true := rfl

/--
Non-Vacuity Witness 7 (Kernel 4 + `Oracle.replay` — session matter-claim exclusivity):
`core.bot1` (`sessions = 2`) starts `s1` and `s2`; `s1` claims matter `m1`; `s2`'s `CLAIM` on `m1`
is VOID with `h-session-matter` (`session-matter`).
-/
theorem witness_kernel4_session_claim_exclusive :
    let b1 : BotEntry := { addr := "core.bot1", answeredBy := "person.alice", signingKey := none, grants := [], sessions := 2 }
    let gDoc : GovBody :=
      { kind := .personal, signing := .optional, hasRootKeys := false, rootHolder := none,
        rootKeys := [], people := [aliceOwner], bots := [b1], teams := [],
        retiredPeople := [], retiredIdentities := [], retiredKeys := [], revokedKeys := [] }
    let g1 := mkTestHail "events/governance/0001.txt" "hg1" .pass (some "20261210T100000Z-gggggg")
                (some "GOVERNANCE") "person.alice" ["none"] ["none"] [] [] (some gDoc)
    let hS1 := { mkTestHail "events/0002.txt" "hs1" .pass (some "20261210T100100Z-s11111")
                   (some "START") "person.alice" ["none"] ["20261210T100000Z-gggggg hg1"] [] with
                 bot := some "core.bot1", sessionHdr := some "sess1" }
    let hS2 := { mkTestHail "events/0003.txt" "hs2" .pass (some "20261210T100200Z-s22222")
                   (some "START") "person.alice" ["none"] ["20261210T100100Z-s11111 hs1"] [] with
                 bot := some "core.bot1", sessionHdr := some "sess2" }
    let hC1 := { mkTestHail "events/0004.txt" "hc1" .pass (some "20261210T100300Z-c11111")
                   (some "CLAIM") "core.bot1" ["none"] ["20261210T100200Z-s22222 hs2"] [] [] none (some "other/m1") with
                 session := some "sess1", bot := some "core.bot1", sessionHdr := some "sess1" }
    let hC2 := { mkTestHail "events/0005.txt" "hc2" .pass (some "20261210T100400Z-c22222")
                   (some "CLAIM") "core.bot1" ["none"] ["20261210T100300Z-c11111 hc1"] [] [] none (some "other/m1") with
                 session := some "sess2", bot := some "core.bot1", sessionHdr := some "sess2" }
    let recIn : RecordInput :=
      { complete := true, pin := none,
        commits := [{ adds := [g1] }, { adds := [hS1] }, { adds := [hS2] }, { adds := [hC1] }, { adds := [hC2] }] }
    (match replay recIn with
     | .read _ _ [r0, r1, r2, r3, r4] _ _ _ _ _ _ _ [sr1, sr2] _ _ =>
       r0.result == "stands" && r1.result == "stands" && r2.result == "stands" &&
       r3.result == "stands" &&
       r4.result == "void" && r4.code == some "h-session-matter" && r4.fact == some "session-matter" &&
       sr1.holds == ["other/m1"] && sr2.holds == []
     | _ => false) = true := rfl

/--
Non-Vacuity Witness 8 (Kernel 4 + `Oracle.replay` — `define.usage-adds` argument order & `counter-reset`):
Three cumulative `USAGE` checkpoints for `core.bot1` (`sess1`) report counter `in` = 10, then 25, then 7.
`Oracle.replay` emits:
- checkpoint 1: `adds = [("m", [("in", 10)])]`, `marks = []`
- checkpoint 2: `adds = [("m", [("in", 15)])]`, `marks = []`
- checkpoint 3: `adds = [("m", [("in", 7)])]`, `marks = ["counter-reset"]`
Pins exact argument order `(wasVal, nowVal)` passed from `Oracle.projectUsage` to `Kernel4.usageDelta`.
-/
theorem witness_kernel4_usage_cumulative_and_reset :
    let b1 : BotEntry := { addr := "core.bot1", answeredBy := "person.alice", signingKey := none, grants := [] }
    let gDoc : GovBody :=
      { kind := .personal, signing := .optional, hasRootKeys := false, rootHolder := none,
        rootKeys := [], people := [aliceOwner], bots := [b1], teams := [],
        retiredPeople := [], retiredIdentities := [], retiredKeys := [], revokedKeys := [] }
    let g1 := mkTestHail "events/governance/0001.txt" "hg1" .pass (some "20261210T100000Z-gggggg")
                (some "GOVERNANCE") "person.alice" ["none"] ["none"] [] [] (some gDoc)
    let mkU (path sha rid afterRef atT : String) (cnt : Nat) : HailInput :=
      { mkTestHail path sha .pass (some rid) (some "USAGE") "core.bot1" ["none"] [afterRef] [] with
        bot := some "core.bot1", sessionHdr := some "sess1", writtenAt := some atT,
        usageBody := some { mode := "cumulative", windowEnd := none, models := [("m", [("in", cnt)])] } }
    let u1 := mkU "events/0002.txt" "hu1" "20261210T100100Z-u11111" "20261210T100000Z-gggggg hg1" "2026-12-10T10:01:00Z" 10
    let u2 := mkU "events/0003.txt" "hu2" "20261210T100200Z-u22222" "20261210T100100Z-u11111 hu1" "2026-12-10T10:02:00Z" 25
    let u3 := mkU "events/0004.txt" "hu3" "20261210T100300Z-u33333" "20261210T100200Z-u22222 hu2" "2026-12-10T10:03:00Z" 7
    let recIn : RecordInput :=
      { complete := true, pin := none,
        commits := [{ adds := [g1] }, { adds := [u1] }, { adds := [u2] }, { adds := [u3] }] }
    (match replay recIn with
     | .read _ _ [r0, r1, r2, r3] _ _ _ _ _ _ _ _ [ur1, ur2, ur3] _ =>
       r0.result == "stands" && r1.result == "stands" && r2.result == "stands" && r3.result == "stands" &&
       ur1.adds == [("m", [("in", 10)])] && ur1.marks == [] &&
       ur2.adds == [("m", [("in", 15)])] && ur2.marks == [] &&
       ur3.adds == [("m", [("in", 7)])] && ur3.marks == ["counter-reset"]
     | _ => false) = true := rfl

end HailProofs.OracleRefinement
