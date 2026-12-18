import HailProofs.Basic

/-!
# Kernel 3: Matters, `until` Grant Permanence, and Multi-Link DAG Acyclicity

Formalizes and proves the universal invariants of Stage 3 Area 3c Part 1 (`rules-1.toml`):
- `define.matter`, `define.matters-there`, `define.matter-does`
- `define.grant-in-force` (reopening a closed matter never revives an `until` grant)
- `define.matter-known`, `define.matter-no-cycle` (simultaneous `matter-parent` +
  multiple `matter-serves` links from one hail preserve global graph acyclicity in
  any fall-free execution)
- `pass.matters` (void-at-landing hails have zero effect)

## Proof Provenance
- **Kind 1/2 (bridged to `Oracle.lean` in `OracleRefinement.lean`):** `grantInForce`
  (exact equality `oracle_grantInForce_*_eq_kernel3`), plus `oracle_applyMatterDoes_absent_noop`,
  `oracle_applyMatterDoes_monotone`, and `oracle_grant_never_revives_after_close`.
- **Kind 3 (standalone model proofs — NOT proven linked to `Oracle.lean`):** `ValidMatterTrace`,
  `Acyclic`, `ClosedLinks`, `replayMatters`, `applyAction`, and the star-extension DAG
  acyclicity theorems (`star_extension_preserves_acyclic`, `validStep_preserves_closed_and_acyclic`,
  `replayMatters_from_empty_acyclic`). Executable conformance of `Oracle.fMatterNoCycle` and
  `Oracle.leadsTo` rests on the 616 held record vectors (`modelled-rules.toml`, out of 786)
  and `witness_kernel3_cycle_refused`.

All proofs use pure Lean 4 `Init` only (zero `sorry`, zero extra axioms).
-/

namespace HailProofs.Kernel3

/-- A matter is permanently identified by its opening hail's `(id, hash)` (`define.matter`). -/
abbrev MatterId := HailRef

/-- Projected state of a single matter (`define.matter`, `define.matter-does`). -/
structure MatterState where
  name : String
  shortName : String
  title : String
  team : Option String
  parent : Option MatterId
  serves : List MatterId
  tags : List String
  isOpen : Bool
  /-- True iff at least one counting hail has closed this matter (`define.grant-in-force`). -/
  everClosed : Bool
  deriving DecidableEq, Repr

/-- Partial map of matters currently present in the record (`define.matters-there`). -/
abbrev MatterStore := MatterId → Option MatterState

/-- Empty store before any matter opens. -/
def emptyStore : MatterStore := fun _ => none

/-- Effect of one counting hail of `pass.matters` (`define.matter-does`). -/
inductive MatterAction where
  | openMatter
      (id : MatterId)
      (name shortName title : String)
      (team : Option String)
      (parent : Option MatterId)
      (serves : List MatterId)
      (tags : List String)
  | updateMatter
      (id : MatterId)
      (newName : Option String)
      (newTitle : Option String)
      (newParent : Option MatterId)
      (addServes : List MatterId)
      (addTags : List String)
      (newStatus : Option Bool)
  deriving DecidableEq, Repr

/-- Update one entry in a `MatterStore`. -/
def storeSet (store : MatterStore) (m : MatterId) (st : MatterState) : MatterStore :=
  fun x => if x = m then some st else store x

/-- Apply one counting hail's action to `store` (`define.matters-there`, `define.matter-does`). -/
def applyAction (store : MatterStore) (act : MatterAction) : MatterStore :=
  match act with
  | MatterAction.openMatter m name shortName title team parent serves tags =>
    storeSet store m {
      name := name
      shortName := shortName
      title := title
      team := team
      parent := parent
      serves := serves
      tags := tags
      isOpen := true
      everClosed := false
    }
  | MatterAction.updateMatter m newName newTitle newParent addServes addTags newStatus =>
    match store m with
    | none => store -- "A hail that counts and is of a matter that is not there does nothing."
    | some st =>
      storeSet store m {
        name := newName.getD st.name
        shortName := st.shortName
        title := newTitle.getD st.title
        team := st.team
        parent := match newParent with | some p => some p | none => st.parent
        serves := st.serves ++ addServes
        tags := st.tags ++ addTags
        isOpen := newStatus.getD st.isOpen
        everClosed := st.everClosed || (newStatus == some false)
      }

/-- Replay a list of counting matter actions in landing order. -/
def replayMatters (store : MatterStore) : List MatterAction → MatterStore
  | [] => store
  | a :: rest => replayMatters (applyAction store a) rest

-- ============================================================================
-- Part A: Directed Link Graph & Reachability (`define.matter-no-cycle`)
-- ============================================================================

/--
One directed step from `u` to `v` in `store` (`define.matter-no-cycle`):
`u` is present in `store`, and `v` is `u`'s `parent` or in `u`'s `serves`.
A matter not in `store` leads nowhere.
-/
def LinkEdge (store : MatterStore) (u v : MatterId) : Prop :=
  ∃ st, store u = some st ∧ (st.parent = some v ∨ v ∈ st.serves)

/-- Transitive closure (1 or more steps) of `LinkEdge`. -/
inductive Reachable (store : MatterStore) : MatterId → MatterId → Prop where
  | single {u v : MatterId} : LinkEdge store u v → Reachable store u v
  | step {u v w : MatterId} : LinkEdge store u v → Reachable store v w → Reachable store u w

theorem reachable_trans {store : MatterStore} {u v w : MatterId}
    (h₁ : Reachable store u v) (h₂ : Reachable store v w) : Reachable store u w := by
  induction h₁ with
  | single he => exact Reachable.step he h₂
  | step he _ ih => exact Reachable.step he (ih h₂)

/-- Global acyclicity of the combined `parent` + `serves` graph. -/
def Acyclic (store : MatterStore) : Prop :=
  ∀ u, ¬ Reachable store u u

/-- Link closure (`define.matter-known`): every link target exists in `store`. -/
def ClosedLinks (store : MatterStore) : Prop :=
  ∀ u v, LinkEdge store u v → ∃ st, store v = some st

theorem emptyStore_acyclic : Acyclic emptyStore := by
  intro u h
  cases h with
  | single he => rcases he with ⟨_, hnone, _⟩; simp [emptyStore] at hnone
  | step he _ => rcases he with ⟨_, hnone, _⟩; simp [emptyStore] at hnone

theorem emptyStore_closed : ClosedLinks emptyStore := by
  intro u v he
  rcases he with ⟨_, hnone, _⟩
  simp [emptyStore] at hnone

-- ============================================================================
-- Part B: `rule.matter` Step Validity (fall-free rules)
-- ============================================================================

/-- Targets introduced by a `MatterAction` (its parent if set, and its added serves). -/
def actionLinkTargets : MatterAction → List MatterId
  | MatterAction.openMatter _ _ _ _ _ parent serves _ =>
    match parent with | some p => p :: serves | none => serves
  | MatterAction.updateMatter _ _ _ newParent addServes _ _ =>
    match newParent with | some p => p :: addServes | none => addServes

/--
A `MatterAction` satisfies the structural facts of `rule.matter` against `store`:
- `openMatter m ...`: `m` is fresh (`store m = none`, guaranteed by `lands-once`),
  and every target in `parent`/`serves` is already in `store` (`define.matter-known`).
- `updateMatter m ...`: `m` is in `store`, every new target is in `store` (`define.matter-known`),
  and for every new target `t`, `t ≠ m` and `¬ Reachable store t m` (`define.matter-no-cycle`).
-/
def ValidMatterStep (store : MatterStore) : MatterAction → Prop
  | MatterAction.openMatter m _ _ _ _ parent serves _ =>
    store m = none ∧
    (∀ p, parent = some p → ∃ st, store p = some st) ∧
    (∀ s ∈ serves, ∃ st, store s = some st)
  | MatterAction.updateMatter m _ _ newParent addServes _ _ =>
    (∃ st, store m = some st) ∧
    (∀ p, newParent = some p → (∃ st, store p = some st) ∧ p ≠ m ∧ ¬ Reachable store p m) ∧
    (∀ s ∈ addServes, (∃ st, store s = some st) ∧ s ≠ m ∧ ¬ Reachable store s m)

/-- A valid fall-free trace of standing matter hails starting from `store`. -/
inductive ValidMatterTrace : MatterStore → List MatterAction → Prop where
  | nil (store : MatterStore) : ValidMatterTrace store []
  | cons {store : MatterStore} {a : MatterAction} {rest : List MatterAction} :
      ValidMatterStep store a →
      ValidMatterTrace (applyAction store a) rest →
      ValidMatterTrace store (a :: rest)

-- ============================================================================
-- Part C: Monotonicity of Existence, Tags, Serves, and `everClosed`
-- ============================================================================

/--
Theorem 1 (`define.matters-there` no-op on absent matter):
Updating a matter that is not in `store` leaves `store` completely unchanged.
-/
theorem update_absent_noop (store : MatterStore) (m : MatterId)
    (hnone : store m = none)
    (newName newTitle : Option String) (newParent : Option MatterId)
    (addServes : List MatterId) (addTags : List String) (newStatus : Option Bool) :
    applyAction store (MatterAction.updateMatter m newName newTitle newParent addServes addTags newStatus) = store := by
  simp [applyAction, hnone]

/--
Helper: one valid step preserves existence, `tags`, `serves`, and `everClosed`
for every matter already in `store`.
-/
theorem validStep_monotone {store : MatterStore} {a : MatterAction}
    (hv : ValidMatterStep store a) {m : MatterId} {st : MatterState}
    (hm : store m = some st) :
    ∃ st', applyAction store a m = some st' ∧
      (∀ t ∈ st.tags, t ∈ st'.tags) ∧
      (∀ s ∈ st.serves, s ∈ st'.serves) ∧
      (st.everClosed = true → st'.everClosed = true) := by
  cases a with
  | openMatter m' name shortName title team parent serves tags =>
    have hfresh : store m' = none := hv.1
    have hne : m ≠ m' := by
      intro heq; subst heq; rw [hfresh] at hm; simp at hm
    refine ⟨st, ?_, fun _ h => h, fun _ h => h, fun h => h⟩
    simp [applyAction, storeSet, hne, hm]
  | updateMatter m' newName newTitle newParent addServes addTags newStatus =>
    by_cases heq : m = m'
    · subst heq
      simp only [applyAction, hm, storeSet, ↓reduceIte]
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · intro t ht; exact List.mem_append_left addTags ht
      · intro s hs; exact List.mem_append_left addServes hs
      · intro hc; simp [hc]
    · rcases hv.1 with ⟨st', hm'⟩
      refine ⟨st, ?_, fun _ h => h, fun _ h => h, fun h => h⟩
      simp [applyAction, hm', storeSet, heq, hm]

/--
Theorem 2 (`define.matter-does` & `define.grant-in-force` global monotonicity):
Across ANY valid fall-free trace of matter hails:
1. Every existing matter remains present;
2. Its `tags` only grow (e.g., `security` can never be removed);
3. Its `serves` links only grow;
4. Once `everClosed = true`, it stays `true` forever (even if later hails reopen the matter!).
-/
theorem validTrace_monotone {store : MatterStore} {trace : List MatterAction}
    (ht : ValidMatterTrace store trace) {m : MatterId} {st : MatterState}
    (hm : store m = some st) :
    ∃ st', replayMatters store trace m = some st' ∧
      (∀ t ∈ st.tags, t ∈ st'.tags) ∧
      (∀ s ∈ st.serves, s ∈ st'.serves) ∧
      (st.everClosed = true → st'.everClosed = true) := by
  induction ht generalizing st with
  | nil _ =>
    exact ⟨st, hm, fun _ h => h, fun _ h => h, fun h => h⟩
  | cons hv _ ih =>
    rcases validStep_monotone hv hm with ⟨st₁, hm₁, htags₁, hserves₁, hcl₁⟩
    rcases ih hm₁ with ⟨st₂, hm₂, htags₂, hserves₂, hcl₂⟩
    exact ⟨st₂, hm₂,
      fun t h => htags₂ t (htags₁ t h),
      fun s h => hserves₂ s (hserves₁ s h),
      fun h => hcl₂ (hcl₁ h)⟩

-- ============================================================================
-- Part D: `define.grant-in-force` — Permanent Expiry of `until` Grants
-- ============================================================================

/-- Whether a grant with optional `until` matter is in force at `store` (`define.grant-in-force`). -/
def grantInForce (store : MatterStore) (untilMatter : Option MatterId) : Bool :=
  match untilMatter with
  | none => true
  | some m =>
    match store m with
    | none => false
    | some st => !st.everClosed

/-- Theorem 3 (`define.grant-in-force`): a grant without `until` is always in force. -/
theorem grant_no_until_always_in_force (store : MatterStore) :
    grantInForce store none = true := rfl

/-- Theorem 4 (`define.grant-in-force`): a grant naming an absent matter is not in force. -/
theorem grant_absent_matter_not_in_force (store : MatterStore) (m : MatterId)
    (hnone : store m = none) :
    grantInForce store (some m) = false := by
  simp [grantInForce, hnone]

/--
Theorem 5 (`define.grant-in-force` — Reopening never revives a grant!):
Once a counting hail closes matter `m` (`newStatus = some false`), for ANY subsequent
valid fall-free trace `rest` (even one that reopens `m` with `newStatus = some true`),
any grant carrying `until = some m` is NEVER in force again.
-/
theorem grant_never_revives_after_close
    {store : MatterStore} {m : MatterId} {st : MatterState}
    (hm : store m = some st)
    (newName newTitle : Option String) (newParent : Option MatterId)
    (addServes : List MatterId) (addTags : List String)
    {rest : List MatterAction}
    (hcloseAct : ValidMatterTrace
      (applyAction store (MatterAction.updateMatter m newName newTitle newParent addServes addTags (some false)))
      rest) :
    grantInForce
      (replayMatters
        (applyAction store (MatterAction.updateMatter m newName newTitle newParent addServes addTags (some false)))
        rest)
      (some m) = false := by
  have hm₁ : applyAction store (MatterAction.updateMatter m newName newTitle newParent addServes addTags (some false)) m =
      some {
        name := newName.getD st.name
        shortName := st.shortName
        title := newTitle.getD st.title
        team := st.team
        parent := match newParent with | some p => some p | none => st.parent
        serves := st.serves ++ addServes
        tags := st.tags ++ addTags
        isOpen := (some false).getD st.isOpen
        everClosed := st.everClosed || (some false == some false)
      } := by
    simp [applyAction, hm, storeSet]
    cases newParent <;> rfl
  rcases validTrace_monotone hcloseAct hm₁ with ⟨st₂, hm₂, _, _, hcl⟩
  have hec₂ : st₂.everClosed = true := hcl (by simp)
  simp [grantInForce, hm₂, hec₂]

-- ============================================================================
-- Part E: `define.matter-no-cycle` — Simultaneous Multi-Link Acyclicity Theorem
-- ============================================================================

/--
Helper 1: If `store'` only adds/changes outgoing edges at `m`, then any path in `store'`
from `u ≠ m` to `m` already existed in `store` (take the first arrival at `m`).
-/
private theorem star_path_to_m_in_old
    {store store' : MatterStore} {m : MatterId}
    (hother : ∀ u v, u ≠ m → LinkEdge store' u v → LinkEdge store u v) :
    ∀ {u w : MatterId}, Reachable store' u w → w = m → u ≠ m → Reachable store u m := by
  intro u w h
  induction h with
  | @single a b hab =>
    intro hbm ham
    subst hbm
    exact Reachable.single (hother a b ham hab)
  | @step a b c hab _ ih =>
    intro hcm ham
    have hab_old : LinkEdge store a b := hother a b ham hab
    by_cases hbm : b = m
    · subst hbm
      exact Reachable.single hab_old
    · exact Reachable.step hab_old (ih hcm hbm)

/--
Helper 2: Under the star-extension hypotheses (`define.matter-no-cycle`),
`m` cannot reach itself in `store'`.
-/
private theorem star_no_cycle_at_m
    {store store' : MatterStore} {m : MatterId}
    (hother : ∀ u v, u ≠ m → LinkEdge store' u v → LinkEdge store u v)
    (hfrom_m : ∀ v, LinkEdge store' m v →
      LinkEdge store m v ∨ (v ≠ m ∧ ¬ Reachable store v m))
    (hacyc : Acyclic store) :
    ¬ Reachable store' m m := by
  intro h
  cases h with
  | single hmm =>
    rcases hfrom_m m hmm with hold | ⟨hne, _⟩
    · exact hacyc m (Reachable.single hold)
    · exact hne rfl
  | @step _ v _ hmv hvm =>
    rcases hfrom_m v hmv with hold | ⟨hne, hnoreach⟩
    · by_cases hveq : v = m
      · subst hveq; exact hacyc _ (Reachable.single hold)
      · exact hacyc m (Reachable.step hold (star_path_to_m_in_old hother hvm rfl hveq))
    · exact hnoreach (star_path_to_m_in_old hother hvm rfl hne)

/--
Helper 3: Any path in `store'` either stayed entirely in `store`, or passed through `m`.
-/
private theorem star_path_decomp
    {store store' : MatterStore} {m : MatterId}
    (hother : ∀ u v, u ≠ m → LinkEdge store' u v → LinkEdge store u v) :
    ∀ {u w : MatterId}, Reachable store' u w →
      Reachable store u w ∨
      ((u = m ∨ Reachable store' u m) ∧ (w = m ∨ Reachable store' m w)) := by
  intro u w h
  induction h with
  | @single a b hab =>
    by_cases ham : a = m
    · subst ham
      exact Or.inr ⟨Or.inl rfl, Or.inr (Reachable.single hab)⟩
    · exact Or.inl (Reachable.single (hother a b ham hab))
  | @step a b c hab hbc ih =>
    by_cases ham : a = m
    · subst ham
      exact Or.inr ⟨Or.inl rfl, Or.inr (Reachable.step hab hbc)⟩
    · rcases ih with hbc_old | ⟨hbm, hmc⟩
      · exact Or.inl (Reachable.step (hother a b ham hab) hbc_old)
      · refine Or.inr ⟨Or.inr ?_, hmc⟩
        rcases hbm with rfl | hbm'
        · exact Reachable.single hab
        · exact Reachable.step hab hbm'

/--
Theorem 6 (Star-Extension Acyclicity — Soundness of simultaneous `matter-parent` + `matter-serves`):
Modifying outgoing edges ONLY at one vertex `m`, where every new target `t` satisfies
`t ≠ m ∧ ¬ Reachable store t m`, ALWAYS preserves global acyclicity of the graph —
even when one hail sets `matter-parent` and adds multiple `matter-serves` links at once.
-/
theorem star_extension_preserves_acyclic
    {store store' : MatterStore} {m : MatterId}
    (hother : ∀ u v, u ≠ m → LinkEdge store' u v → LinkEdge store u v)
    (hfrom_m : ∀ v, LinkEdge store' m v →
      LinkEdge store m v ∨ (v ≠ m ∧ ¬ Reachable store v m))
    (hacyc : Acyclic store) :
    Acyclic store' := by
  intro x hxx
  rcases star_path_decomp hother hxx with hold | ⟨hxm, hmx⟩
  · exact hacyc x hold
  · have hno := star_no_cycle_at_m hother hfrom_m hacyc
    rcases hxm with rfl | hxm'
    · exact hno hxx
    · rcases hmx with rfl | hmx'
      · exact hno hxx
      · exact hno (reachable_trans hmx' hxm')

/--
Theorem 7 (`define.matter-known` + `define.matter-no-cycle` single-step preservation):
Every valid matter step preserves BOTH `ClosedLinks` AND `Acyclic`.
-/
theorem validStep_preserves_closed_and_acyclic
    {store : MatterStore} {a : MatterAction}
    (hclosed : ClosedLinks store) (hacyc : Acyclic store)
    (hv : ValidMatterStep store a) :
    ClosedLinks (applyAction store a) ∧ Acyclic (applyAction store a) := by
  cases a with
  | openMatter m name shortName title team parent serves tags =>
    rcases hv with ⟨hfresh, hparent, hserves⟩
    have hother : ∀ u v, u ≠ m → LinkEdge (applyAction store (MatterAction.openMatter m name shortName title team parent serves tags)) u v → LinkEdge store u v := by
      intro u v hne ⟨st, hu, hlink⟩
      simp only [applyAction, storeSet, hne, ↓reduceIte] at hu
      exact ⟨st, hu, hlink⟩
    have hclosed' : ClosedLinks (applyAction store (MatterAction.openMatter m name shortName title team parent serves tags)) := by
      intro u v ⟨st, hu, hlink⟩
      by_cases hum : u = m
      · subst hum
        simp only [applyAction, storeSet, ↓reduceIte, Option.some.injEq] at hu
        subst hu
        have hv_in_store : ∃ stv, store v = some stv := by
          rcases hlink with hp | hs
          · exact hparent v hp
          · exact hserves v hs
        rcases hv_in_store with ⟨stv, hstv⟩
        have hvm : v ≠ u := by
          intro hEq; subst hEq; rw [hfresh] at hstv; simp at hstv
        exact ⟨stv, by simp [applyAction, storeSet, hvm, hstv]⟩
      · simp only [applyAction, storeSet, hum, ↓reduceIte] at hu
        rcases hclosed u v ⟨st, hu, hlink⟩ with ⟨stv, hstv⟩
        have hvm : v ≠ m := by
          intro hEq; subst hEq; rw [hfresh] at hstv; simp at hstv
        exact ⟨stv, by simp [applyAction, storeSet, hvm, hstv]⟩
    have hfrom_m : ∀ v, LinkEdge (applyAction store (MatterAction.openMatter m name shortName title team parent serves tags)) m v →
        LinkEdge store m v ∨ (v ≠ m ∧ ¬ Reachable store v m) := by
      intro v ⟨st, hm', hlink⟩
      simp only [applyAction, storeSet, ↓reduceIte, Option.some.injEq] at hm'
      subst hm'
      have hv_in_store : ∃ stv, store v = some stv := by
        rcases hlink with hp | hs
        · exact hparent v hp
        · exact hserves v hs
      rcases hv_in_store with ⟨stv, hstv⟩
      have hvm : v ≠ m := by
        intro hEq; subst hEq; rw [hfresh] at hstv; simp at hstv
      right
      refine ⟨hvm, ?_⟩
      -- Since `ClosedLinks store` holds and `store m = none`, NO edge in `store` ends at `m`,
      -- so nothing in `store` can reach `m`.
      intro hreach
      have hlast : ∀ {x y : MatterId}, Reachable store x y → ∃ sty, store y = some sty := by
        intro x y hr
        induction hr with
        | single he => exact hclosed _ _ he
        | step _ _ ih => exact ih
      rcases hlast hreach with ⟨stm, hstm⟩
      rw [hfresh] at hstm
      simp at hstm
    exact ⟨hclosed', star_extension_preserves_acyclic hother hfrom_m hacyc⟩
  | updateMatter m newName newTitle newParent addServes addTags newStatus =>
    rcases hv with ⟨⟨stm, hm⟩, hparent, hserves⟩
    have hother : ∀ u v, u ≠ m →
        LinkEdge (applyAction store (MatterAction.updateMatter m newName newTitle newParent addServes addTags newStatus)) u v →
        LinkEdge store u v := by
      intro u v hne ⟨st, hu, hlink⟩
      simp only [applyAction, hm, storeSet, hne, ↓reduceIte] at hu
      exact ⟨st, hu, hlink⟩
    have hclosed' : ClosedLinks (applyAction store (MatterAction.updateMatter m newName newTitle newParent addServes addTags newStatus)) := by
      intro u v ⟨st, hu, hlink⟩
      have hex_in_old : ∃ stv, store v = some stv := by
        by_cases hum : u = m
        · subst hum
          simp only [applyAction, hm, storeSet, ↓reduceIte, Option.some.injEq] at hu
          subst hu
          rcases hlink with hp | hs
          · cases hnp : newParent with
            | none =>
              simp only [hnp] at hp
              exact hclosed u v ⟨stm, hm, Or.inl hp⟩
            | some p =>
              simp only [hnp, Option.some.injEq] at hp
              subst hp
              exact (hparent p hnp).1
          · rcases List.mem_append.mp hs with hs_old | hs_new
            · exact hclosed u v ⟨stm, hm, Or.inr hs_old⟩
            · exact (hserves v hs_new).1
        · simp only [applyAction, hm, storeSet, hum, ↓reduceIte] at hu
          exact hclosed u v ⟨st, hu, hlink⟩
      rcases hex_in_old with ⟨stv, hstv⟩
      by_cases hvm : v = m
      · subst hvm
        simp only [applyAction, hm, storeSet, ↓reduceIte]
        exact ⟨_, rfl⟩
      · exact ⟨stv, by simp [applyAction, hm, storeSet, hvm, hstv]⟩
    have hfrom_m : ∀ v,
        LinkEdge (applyAction store (MatterAction.updateMatter m newName newTitle newParent addServes addTags newStatus)) m v →
        LinkEdge store m v ∨ (v ≠ m ∧ ¬ Reachable store v m) := by
      intro v ⟨st, hm', hlink⟩
      simp only [applyAction, hm, storeSet, ↓reduceIte, Option.some.injEq] at hm'
      subst hm'
      rcases hlink with hp | hs
      · cases hnp : newParent with
        | none =>
          simp only [hnp] at hp
          exact Or.inl ⟨stm, hm, Or.inl hp⟩
        | some p =>
          simp only [hnp, Option.some.injEq] at hp
          subst hp
          exact Or.inr (hparent p hnp).2
      · rcases List.mem_append.mp hs with hs_old | hs_new
        · exact Or.inl ⟨stm, hm, Or.inr hs_old⟩
        · exact Or.inr (hserves v hs_new).2
    exact ⟨hclosed', star_extension_preserves_acyclic hother hfrom_m hacyc⟩

/--
Theorem 8 (`define.matter-no-cycle` Global Trace Acyclicity):
Starting from the empty record, EVERY valid fall-free trace of standing matter hails
produces a globally acyclic, link-closed matter graph (no cycles via `parent` or `serves`).
-/
theorem validTrace_preserves_closed_and_acyclic
    {store : MatterStore} {trace : List MatterAction}
    (hclosed : ClosedLinks store) (hacyc : Acyclic store)
    (ht : ValidMatterTrace store trace) :
    ClosedLinks (replayMatters store trace) ∧ Acyclic (replayMatters store trace) := by
  induction ht with
  | nil _ => exact ⟨hclosed, hacyc⟩
  | cons hv _ ih =>
    rcases validStep_preserves_closed_and_acyclic hclosed hacyc hv with ⟨hc', ha'⟩
    exact ih hc' ha'

theorem replayMatters_from_empty_acyclic {trace : List MatterAction}
    (ht : ValidMatterTrace emptyStore trace) :
    ClosedLinks (replayMatters emptyStore trace) ∧ Acyclic (replayMatters emptyStore trace) :=
  validTrace_preserves_closed_and_acyclic emptyStore_closed emptyStore_acyclic ht

-- ============================================================================
-- Part F: `pass.matters` — Void-at-Landing Hails Have Zero Effect
-- ============================================================================

/--
A matter-pass entry pairs an optional `MatterAction` with whether `rule.matter`
let the hail stand at landing (`pass.matters`: a void hail is never of a matter
and does nothing, whatever lands or falls later).
-/
structure MatterPassEntry where
  stoodAtLanding : Bool
  stillCounts : Bool
  action : MatterAction
  deriving DecidableEq, Repr

/-- Replay only entries that BOTH stood at landing AND still count (`define.matters-there`). -/
def replayEntries (store : MatterStore) : List MatterPassEntry → MatterStore
  | [] => store
  | e :: rest =>
    let next := if e.stoodAtLanding && e.stillCounts then applyAction store e.action else store
    replayEntries next rest

/--
Theorem 9 (`pass.matters` void-at-landing zero effect):
Inserting or removing a hail that failed `rule.matter` at landing (`stoodAtLanding = false`)
NEVER affects the projected `MatterStore` or `grantInForce`, regardless of `stillCounts`
(i.e. regardless of any later revocations or falls).
-/
theorem void_matter_hail_zero_effect (store : MatterStore) (e : MatterPassEntry)
    (rest : List MatterPassEntry) (hvoid : e.stoodAtLanding = false) :
    replayEntries store (e :: rest) = replayEntries store rest := by
  simp [replayEntries, hvoid]

end HailProofs.Kernel3

