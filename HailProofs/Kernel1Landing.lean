import HailProofs.Basic

/-!
# Kernel 1: Landing Order, `lands-once`, `after` DAG, and `later-version` Prefix Soundness

Formalizes and proves the universal invariants of:
- `define.record` (`rules-1.toml`)
- `define.landing` (`rules-1.toml`)
- `define.ancestors` (`rules-1.toml`)
- `define.lands-once` (`rules-1.toml`)
- `define.later-version` and `define.first-not-judged` (`rules-1.toml`)

## Proof Provenance
- **Kind 1 (direct-execution in `Oracle.lean`):** `bytePathLt`, `isIdHolderBool`.
- **Kind 2 (bridged to `Oracle.lean` in `OracleRefinement.lean`):** `holdsId`, `isDuplicate`,
  `isStopFile`, `BeforeStop`.
- **Kind 3 (standalone model proofs — NOT proven linked to `Oracle.lean`):** `IsParent`,
  `IsAncestor`, and the ancestor acyclicity/prefix-stability theorems (`isAncestor_*`,
  `duplicate_not_ancestor_left`). Executable conformance of `Oracle.ancestorsOf` rests on
  the 616 held record vectors (`modelled-rules.toml`, out of 786).

All proofs use pure Lean 4 `Init` only (zero `sorry`, zero extra axioms).
-/

namespace HailProofs.Kernel1

/-- Repository-relative path as raw bytes ("in the order of the bytes of their paths"). -/
abbrev BytePath := List UInt8

/-- Strict lexicographic byte order on paths. -/
def bytePathLt : BytePath → BytePath → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else bytePathLt as bs

theorem bytePathLt_irrefl (p : BytePath) : bytePathLt p p = false := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [bytePathLt]
    have h : ¬ (a < a) := Nat.lt_irrefl a.toNat
    simp [h, ih]

theorem bytePathLt_asymm : ∀ {p q : BytePath}, bytePathLt p q = true → bytePathLt q p = false := by
  intro p
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => simp [bytePathLt] at h
    | cons _ _ => rfl
  | cons a as ih =>
    intro q h
    cases q with
    | nil => simp [bytePathLt] at h
    | cons b bs =>
      simp only [bytePathLt] at h ⊢
      by_cases hab : a < b
      · have hba : ¬ (b < a) := by
          intro hba
          exact Nat.lt_asymm hab hba
        simp [hab, hba]
      · simp only [hab, ↓reduceIte] at h
        by_cases hba : b < a
        · simp [hba] at h
        · simp only [hba, ↓reduceIte] at h
          simp [hab, hba, ih h]

theorem bytePathLt_trans : ∀ {p q r : BytePath},
    bytePathLt p q = true → bytePathLt q r = true → bytePathLt p r = true := by
  intro p
  induction p with
  | nil =>
    intro q r hpq hqr
    cases q with
    | nil => simp [bytePathLt] at hpq
    | cons _ _ =>
      cases r with
      | nil => simp [bytePathLt] at hqr
      | cons _ _ => rfl
  | cons a as ih =>
    intro q r hpq hqr
    cases q with
    | nil => simp [bytePathLt] at hpq
    | cons b bs =>
      cases r with
      | nil => simp [bytePathLt] at hqr
      | cons c cs =>
        simp only [bytePathLt] at hpq hqr ⊢
        by_cases hab : a < b
        · by_cases hbc : b < c
          · have hac : a < c := Nat.lt_trans hab hbc
            simp [hac]
          · simp only [hbc, ↓reduceIte] at hqr
            by_cases hcb : c < b
            · simp [hcb] at hqr
            · have hbeqc : b = c := UInt8.le_antisymm (UInt8.not_lt.mp hcb) (UInt8.not_lt.mp hbc)
              subst hbeqc
              simp [hab]
        · simp only [hab, ↓reduceIte] at hpq
          by_cases hba : b < a
          · simp [hba] at hpq
          · have haeqb : a = b := UInt8.le_antisymm (UInt8.not_lt.mp hba) (UInt8.not_lt.mp hab)
            subst haeqb
            simp only [hba, ↓reduceIte] at hpq
            by_cases hbc : a < c
            · simp [hbc]
            · simp only [hbc, ↓reduceIte] at hqr
              by_cases hca : c < a
              · simp [hca] at hqr
              · simp only [hca, ↓reduceIte] at hqr
                simp [hbc, hca, ih hpq hqr]

theorem bytePathLt_trichotomy : ∀ (p q : BytePath),
    bytePathLt p q = true ∨ p = q ∨ bytePathLt q p = true := by
  intro p
  induction p with
  | nil =>
    intro q
    cases q with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl rfl
  | cons a as ih =>
    intro q
    cases q with
    | nil => exact Or.inr (Or.inr rfl)
    | cons b bs =>
      by_cases hab : a < b
      · left; simp [bytePathLt, hab]
      · by_cases hba : b < a
        · right; right; simp [bytePathLt, hba]
        · have haeqb : a = b := UInt8.le_antisymm (UInt8.not_lt.mp hba) (UInt8.not_lt.mp hab)
          subst haeqb
          cases ih bs with
          | inl h => left; simp [bytePathLt, hab, h]
          | inr h =>
            cases h with
            | inl heq => right; left; subst heq; rfl
            | inr hgt => right; right; simp [bytePathLt, hba, hgt]

/-- A file under `events/` at the first commit whose tree holds it (`define.landing`). -/
structure LandedFile where
  commitIdx : Nat
  path : BytePath
  hash : Hash
  readableId : Option HailId
  afterRefs : List HailRef
  /-- True iff the file is a GOVERNANCE hail or lies under `events/governance` (`define.later-version`). -/
  isGovOrUnderGov : Bool
  ownReading : OwnReading
  deriving DecidableEq, Repr

/-- Exact commit-then-byte-path order used by `define.lands-once`. -/
def fileKeyLt (a b : LandedFile) : Bool :=
  (a.commitIdx < b.commitIdx) || (a.commitIdx == b.commitIdx && bytePathLt a.path b.path)

theorem fileKeyLt_irrefl (a : LandedFile) : fileKeyLt a a = false := by
  simp [fileKeyLt, Nat.lt_irrefl, bytePathLt_irrefl]

theorem fileKeyLt_asymm {a b : LandedFile} (h : fileKeyLt a b = true) :
    fileKeyLt b a = false := by
  simp only [fileKeyLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [fileKeyLt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  rcases h with hlt | ⟨heq, hpath⟩
  · exact ⟨Nat.not_lt_of_gt hlt, Or.inl (Nat.ne_of_gt hlt)⟩
  · rw [heq]
    exact ⟨Nat.lt_irrefl _, Or.inr (bytePathLt_asymm hpath)⟩

theorem fileKeyLt_trans {a b c : LandedFile}
    (hab : fileKeyLt a b = true) (hbc : fileKeyLt b c = true) :
    fileKeyLt a c = true := by
  simp only [fileKeyLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨heq1, hp1⟩
  · rcases hbc with h2 | ⟨heq2, _⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · rw [← heq2]; exact Or.inl h1
  · rcases hbc with h2 | ⟨heq2, hp2⟩
    · rw [heq1]; exact Or.inl h2
    · exact Or.inr ⟨heq1.trans heq2, bytePathLt_trans hp1 hp2⟩

/-- Distinct `(commitIdx, path)` keys across the landed files of a record. -/
def DistinctKeys (files : List LandedFile) : Prop :=
  ∀ a ∈ files, ∀ b ∈ files, a.commitIdx = b.commitIdx → a.path = b.path → a = b

theorem fileKeyLt_trichotomy_of_distinct {files : List LandedFile} (hd : DistinctKeys files)
    {a b : LandedFile} (ha : a ∈ files) (hb : b ∈ files) :
    fileKeyLt a b = true ∨ a = b ∨ fileKeyLt b a = true := by
  by_cases hlt : a.commitIdx < b.commitIdx
  · left; simp [fileKeyLt, hlt]
  · by_cases hgt : b.commitIdx < a.commitIdx
    · right; right; simp [fileKeyLt, hgt]
    · have hc : a.commitIdx = b.commitIdx := Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)
      rcases bytePathLt_trichotomy a.path b.path with hp | hpeq | hpgt
      · left; simp [fileKeyLt, hc, hp]
      · right; left; exact hd a ha b hb hc hpeq
      · right; right; simp [fileKeyLt, hc, hpgt]

-- ============================================================================
-- 1. `define.lands-once`: Ownership of a HailId
-- ============================================================================

/--
`holdsId files f`: `f` is in `files`, has a readable id `some id`, and no other
file in `files` with that id precedes `f` in commit-then-byte-path order (`define.lands-once`).
-/
def holdsId (files : List LandedFile) (f : LandedFile) : Prop :=
  f ∈ files ∧
  ∃ id, f.readableId = some id ∧
    ∀ g ∈ files, g.readableId = some id → fileKeyLt g f = false

/-- Computable decision procedure for `holdsId` (assuming `f ∈ files`). -/
def isIdHolderBool (files : List LandedFile) (f : LandedFile) : Bool :=
  match f.readableId with
  | none => false
  | some id =>
    files.all fun g =>
      if g.readableId == some id then !fileKeyLt g f else true

theorem isIdHolderBool_iff_holdsId {files : List LandedFile} {f : LandedFile} (hf : f ∈ files) :
    isIdHolderBool files f = true ↔ holdsId files f := by
  constructor
  · intro h
    cases hid : f.readableId with
    | none => simp [isIdHolderBool, hid] at h
    | some id =>
      simp only [isIdHolderBool, hid, List.all_eq_true] at h
      refine ⟨hf, id, hid, ?_⟩
      intro g hg hgid
      have h1 := h g hg
      simp only [hgid, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at h1
      exact h1
  · rintro ⟨_, id, hid, hmin⟩
    simp only [isIdHolderBool, hid, List.all_eq_true]
    intro g hg
    by_cases hgid : g.readableId = some id
    · simp only [hgid, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true']
      exact hmin g hg hgid
    · have hne : (g.readableId == some id) = false := beq_false_of_ne hgid
      simp [hne]

/-- A file is a duplicate (`h-id-duplicate-path`) iff it has a readable id held by an earlier file. -/
def isDuplicate (files : List LandedFile) (f : LandedFile) : Prop :=
  f ∈ files ∧ ∃ id, f.readableId = some id ∧ ∃ g ∈ files, g.readableId = some id ∧ fileKeyLt g f = true

theorem duplicate_not_holdsId {files : List LandedFile} {f : LandedFile}
    (hdup : isDuplicate files f) : ¬ holdsId files f := by
  rintro ⟨_, id₂, hid₂, hmin⟩
  rcases hdup with ⟨_, id₁, hid₁, g, hg, hgid, hlt⟩
  rw [hid₁] at hid₂
  injection hid₂ with heq
  subst heq
  have hfalse := hmin g hg hgid
  rw [hlt] at hfalse
  exact Bool.noConfusion hfalse

theorem readableId_holds_or_duplicate {files : List LandedFile} {f : LandedFile}
    (hf : f ∈ files) {id : HailId} (hid : f.readableId = some id) :
    holdsId files f ∨ isDuplicate files f := by
  cases h : isIdHolderBool files f with
  | true => exact Or.inl ((isIdHolderBool_iff_holdsId hf).mp h)
  | false =>
    right
    simp only [isIdHolderBool, hid, List.all_eq_false] at h
    rcases h with ⟨g, hgin, hbad⟩
    by_cases hgid : g.readableId = some id
    · simp only [hgid, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true, Bool.not_eq_false'] at hbad
      exact ⟨hf, id, hid, g, hgin, hgid, hbad⟩
    · have hne : (g.readableId == some id) = false := beq_false_of_ne hgid
      simp [hne] at hbad

/--
Theorem 1 (`define.lands-once` uniqueness):
At most one file in a record holds any given `HailId`.
-/
theorem holdsId_unique {files : List LandedFile} (hd : DistinctKeys files)
    {f₁ f₂ : LandedFile} (h₁ : holdsId files f₁) (h₂ : holdsId files f₂)
    (hsame : f₁.readableId = f₂.readableId) : f₁ = f₂ := by
  rcases h₁ with ⟨hf₁, id₁, hid₁, hmin₁⟩
  rcases h₂ with ⟨hf₂, id₂, hid₂, hmin₂⟩
  rw [hid₁, hid₂] at hsame
  injection hsame with heq
  subst heq
  rcases fileKeyLt_trichotomy_of_distinct hd hf₁ hf₂ with hlt | heq | hgt
  · have := hmin₂ f₁ hf₁ hid₁; rw [hlt] at this; exact Bool.noConfusion this
  · exact heq
  · have := hmin₁ f₂ hf₂ hid₂; rw [hgt] at this; exact Bool.noConfusion this

/-- Helper: every nonempty list with a strict total order on its elements has a minimum. -/
private theorem exists_min_of_nonempty :
    ∀ (xs : List LandedFile), xs ≠ [] →
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → fileKeyLt x y = true ∨ fileKeyLt y x = true) →
      ∃ m ∈ xs, ∀ g ∈ xs, fileKeyLt g m = false := by
  intro xs
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons x rest ih =>
    intro _ htot
    cases rest with
    | nil =>
      refine ⟨x, List.mem_cons_self, ?_⟩
      intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact fileKeyLt_irrefl _
    | cons y ys =>
      have htot' : ∀ a ∈ (y :: ys), ∀ b ∈ (y :: ys), a ≠ b →
          fileKeyLt a b = true ∨ fileKeyLt b a = true := by
        intro a ha b hb hne
        exact htot a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hne
      rcases ih (List.cons_ne_nil y ys) htot' with ⟨m, hm, hmin⟩
      by_cases hxm : fileKeyLt x m = true
      · refine ⟨x, List.mem_cons_self, ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hgr
        · exact fileKeyLt_irrefl _
        · by_cases hgx : fileKeyLt g x = true
          · have hgm := fileKeyLt_trans hgx hxm
            have := hmin g hgr
            rw [hgm] at this
            exact Bool.noConfusion this
          · exact Bool.eq_false_iff.mpr hgx
      · refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hgr
        · exact Bool.eq_false_iff.mpr hxm
        · exact hmin g hgr

/--
Theorem 2 (`define.lands-once` existence):
If any file in `files` bears `some id`, then some file in `files` holds `id`.
-/
theorem holdsId_exists_of_present {files : List LandedFile} (hd : DistinctKeys files)
    {id : HailId} (hex : ∃ f ∈ files, f.readableId = some id) :
    ∃ h, holdsId files h ∧ h.readableId = some id := by
  let same := files.filter (fun g => g.readableId == some id)
  have hne : same ≠ [] := by
    rcases hex with ⟨f, hf, hfid⟩
    intro hempty
    have hmem : f ∈ same := List.mem_filter.mpr ⟨hf, by simp [hfid]⟩
    rw [hempty] at hmem
    exact List.not_mem_nil hmem
  have htot : ∀ a ∈ same, ∀ b ∈ same, a ≠ b → fileKeyLt a b = true ∨ fileKeyLt b a = true := by
    intro a ha b hb hneab
    have ha' := (List.mem_filter.mp ha).1
    have hb' := (List.mem_filter.mp hb).1
    rcases fileKeyLt_trichotomy_of_distinct hd ha' hb' with h1 | h2 | h3
    · exact Or.inl h1
    · exact absurd h2 hneab
    · exact Or.inr h3
  rcases exists_min_of_nonempty same hne htot with ⟨m, hm, hmin⟩
  have hm_parts := List.mem_filter.mp hm
  have hmid : m.readableId = some id := by
    have := hm_parts.2
    simp only [beq_iff_eq] at this
    exact this
  refine ⟨m, ⟨hm_parts.1, id, hmid, ?_⟩, hmid⟩
  intro g hg hgid
  exact hmin g (List.mem_filter.mpr ⟨hg, by simp [hgid]⟩)

/--
Theorem 3 (`define.lands-once` set invariance):
Who holds an id depends ONLY on the set of landed files (commits and byte paths),
never on the order in which files are enumerated or read within a commit.
-/
theorem holdsId_mem_equiv {l₁ l₂ : List LandedFile}
    (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (f : LandedFile) :
    holdsId l₁ f ↔ holdsId l₂ f := by
  constructor
  · rintro ⟨hf, id, hid, hmin⟩
    exact ⟨(heq f).mp hf, id, hid, fun g hg hgid => hmin g ((heq g).mpr hg) hgid⟩
  · rintro ⟨hf, id, hid, hmin⟩
    exact ⟨(heq f).mpr hf, id, hid, fun g hg hgid => hmin g ((heq g).mp hg) hgid⟩

/--
Theorem 4 (`define.lands-once` prefix permanence):
Appending files from strictly later commits can NEVER revoke or transfer `holdsId`
for any file that landed in an earlier commit.
-/
theorem holdsId_append_later_commits {pfx tail : List LandedFile}
    (hlater : ∀ a ∈ pfx, ∀ b ∈ tail, a.commitIdx < b.commitIdx)
    {f : LandedFile} :
    f ∈ pfx → (holdsId (pfx ++ tail) f ↔ holdsId pfx f) := by
  intro hf
  constructor
  · rintro ⟨_, id, hid, hmin⟩
    exact ⟨hf, id, hid, fun g hg hgid => hmin g (List.mem_append_left tail hg) hgid⟩
  · rintro ⟨_, id, hid, hmin⟩
    refine ⟨List.mem_append_left tail hf, id, hid, ?_⟩
    intro g hg hgid
    rcases List.mem_append.mp hg with hgp | hgt
    · exact hmin g hgp hgid
    · have hlt : f.commitIdx < g.commitIdx := hlater f hf g hgt
      have hkf : fileKeyLt f g = true := by simp [fileKeyLt, hlt]
      exact fileKeyLt_asymm hkf

theorem isDuplicate_append_later_commits {pfx tail : List LandedFile}
    (hlater : ∀ a ∈ pfx, ∀ b ∈ tail, a.commitIdx < b.commitIdx)
    {f : LandedFile} (hf : f ∈ pfx) :
    isDuplicate (pfx ++ tail) f ↔ isDuplicate pfx f := by
  constructor
  · rintro ⟨_, id, hid, g, hg, hgid, hlt⟩
    rcases List.mem_append.mp hg with hgp | hgt
    · exact ⟨hf, id, hid, g, hgp, hgid, hlt⟩
    · have hfg : fileKeyLt f g = true := by simp [fileKeyLt, hlater f hf g hgt]
      have hfalse := fileKeyLt_asymm hfg
      rw [hlt] at hfalse
      exact Bool.noConfusion hfalse
  · rintro ⟨_, id, hid, g, hgp, hgid, hlt⟩
    exact ⟨List.mem_append_left tail hf, id, hid, g, List.mem_append_left tail hgp, hgid, hlt⟩

-- ============================================================================
-- 2. `define.ancestors`: Strict Acyclic Parent / Ancestor DAG & Prefix Invariance
-- ============================================================================

/--
Parent relation over an ordered list of landed hails (`define.ancestors` + `define.lands-once`):
`IsParent order i j` holds iff:
- `i < j < order.length` (parent landed strictly before child),
- `order[i]` holds its id (`holdsId order order[i]`),
- `order[j]` is not a duplicate (`¬ isDuplicate order order[j]`), and
- `order[j]` names `(order[i].id, order[i].hash)` in `afterRefs`.
-/
def IsParent (order : List LandedFile) (i j : Nat) : Prop :=
  ∃ (hi : i < order.length) (hj : j < order.length),
    i < j ∧
    holdsId order order[i] ∧
    ¬ isDuplicate order order[j] ∧
    ∃ id, order[i].readableId = some id ∧
      HailRef.mk id order[i].hash ∈ order[j].afterRefs

/-- Transitive closure of `IsParent`: the `ancestors` relation (`define.ancestors`). -/
inductive IsAncestor (order : List LandedFile) : Nat → Nat → Prop where
  | single {i j : Nat} : IsParent order i j → IsAncestor order i j
  | step {i j k : Nat} : IsParent order i j → IsAncestor order j k → IsAncestor order i k

/--
Theorem 5 (`define.ancestors` strict ordering):
Every ancestor landed strictly earlier in the landing order.
-/
theorem isAncestor_lt {order : List LandedFile} {i j : Nat}
    (h : IsAncestor order i j) : i < j := by
  induction h with
  | single hp =>
    rcases hp with ⟨_, _, hlt, _, _, _⟩
    exact hlt
  | step hp _ ih =>
    rcases hp with ⟨_, _, hlt, _, _, _⟩
    exact Nat.lt_trans hlt ih

/--
Theorem 6 (`define.ancestors` acyclicity / irreflexivity):
No hail is ever its own ancestor.
-/
theorem isAncestor_irrefl {order : List LandedFile} (i : Nat) :
    ¬ IsAncestor order i i := fun h => Nat.lt_irrefl i (isAncestor_lt h)

/--
Theorem 7 (`define.ancestors` asymmetry):
If `i` is an ancestor of `j`, `j` cannot be an ancestor of `i`.
-/
theorem isAncestor_asymm {order : List LandedFile} {i j : Nat}
    (h : IsAncestor order i j) : ¬ IsAncestor order j i :=
  fun h' => Nat.lt_asymm (isAncestor_lt h) (isAncestor_lt h')

/--
Theorem 8 (`define.ancestors` transitivity):
`IsAncestor` is transitive.
-/
theorem isAncestor_trans {order : List LandedFile} {i j k : Nat}
    (h₁ : IsAncestor order i j) (h₂ : IsAncestor order j k) : IsAncestor order i k := by
  induction h₁ with
  | single hp => exact IsAncestor.step hp h₂
  | step hp _ ih => exact IsAncestor.step hp (ih h₂)

/--
Theorem 9 (`define.lands-once` isolation from the `after` graph):
A duplicate-id file is never a parent of any hail, is never an ancestor of any hail,
and has no ancestors of its own.
-/
theorem duplicate_not_parent_left {order : List LandedFile} {i j : Nat}
    (hi : i < order.length) (hdup : isDuplicate order order[i]) :
    ¬ IsParent order i j := by
  rintro ⟨_, _, _, hholds, _, _⟩
  exact duplicate_not_holdsId hdup hholds

theorem duplicate_not_parent_right {order : List LandedFile} {i j : Nat}
    (hj : j < order.length) (hdup : isDuplicate order order[j]) :
    ¬ IsParent order i j := by
  rintro ⟨_, _, _, _, hnotdup, _⟩
  exact hnotdup hdup

theorem duplicate_not_ancestor_left {order : List LandedFile} {i j : Nat}
    (hi : i < order.length) (hdup : isDuplicate order order[i]) :
    ¬ IsAncestor order i j := by
  intro h
  cases h with
  | single hp => exact duplicate_not_parent_left hi hdup hp
  | step hp _ => exact duplicate_not_parent_left hi hdup hp

theorem duplicate_has_no_ancestor {order : List LandedFile} {i j : Nat}
    (hj : j < order.length) (hdup : isDuplicate order order[j]) :
    ¬ IsAncestor order i j := by
  intro h
  induction h with
  | single hp => exact duplicate_not_parent_right hj hdup hp
  | step _ _ ih => exact ih hj hdup

/--
Theorem 10 (`define.ancestors` prefix non-interference):
Appending strictly later commits NEVER changes which earlier hails are parents or
ancestors of which earlier hails — even if an earlier hail named the hash of a file
that landed later.
-/
theorem isParent_append_later_commits {pfx tail : List LandedFile}
    (hlater : ∀ a ∈ pfx, ∀ b ∈ tail, a.commitIdx < b.commitIdx)
    {i j : Nat} (hi : i < pfx.length) (hj : j < pfx.length) :
    IsParent (pfx ++ tail) i j ↔ IsParent pfx i j := by
  have hi' : i < (pfx ++ tail).length := Nat.lt_of_lt_of_le hi (by simp)
  have hj' : j < (pfx ++ tail).length := Nat.lt_of_lt_of_le hj (by simp)
  have hgi : (pfx ++ tail)[i]'hi' = pfx[i]'hi := List.getElem_append_left hi
  have hgj : (pfx ++ tail)[j]'hj' = pfx[j]'hj := List.getElem_append_left hj
  have hmem_i : pfx[i]'hi ∈ pfx := List.getElem_mem hi
  have hmem_j : pfx[j]'hj ∈ pfx := List.getElem_mem hj
  constructor
  · rintro ⟨_, _, hlt, hholds, hnotdup, id, hid, href⟩
    rw [hgi] at hholds hid href
    rw [hgj] at hnotdup href
    exact ⟨hi, hj, hlt,
      (holdsId_append_later_commits hlater hmem_i).mp hholds,
      fun hd => hnotdup ((isDuplicate_append_later_commits hlater hmem_j).mpr hd),
      id, hid, href⟩
  · rintro ⟨_, _, hlt, hholds, hnotdup, id, hid, href⟩
    refine ⟨hi', hj', hlt, ?_, ?_, id, ?_, ?_⟩
    · rw [hgi]; exact (holdsId_append_later_commits hlater hmem_i).mpr hholds
    · rw [hgj]; intro hd; exact hnotdup ((isDuplicate_append_later_commits hlater hmem_j).mp hd)
    · rw [hgi]; exact hid
    · rw [hgi, hgj]; exact href

theorem isAncestor_append_later_commits {pfx tail : List LandedFile}
    (hlater : ∀ a ∈ pfx, ∀ b ∈ tail, a.commitIdx < b.commitIdx)
    {i j : Nat} (hi : i < pfx.length) (hj : j < pfx.length) :
    IsAncestor (pfx ++ tail) i j ↔ IsAncestor pfx i j := by
  constructor
  · intro h
    induction h with
    | single hp =>
      exact IsAncestor.single ((isParent_append_later_commits hlater hi hj).mp hp)
    | @step a b c hp hbc ih =>
      have hlt_bc : b < c := isAncestor_lt hbc
      have hb : b < pfx.length := Nat.lt_trans hlt_bc hj
      exact IsAncestor.step ((isParent_append_later_commits hlater hi hb).mp hp) (ih hb hj)
  · intro h
    induction h with
    | single hp =>
      exact IsAncestor.single ((isParent_append_later_commits hlater hi hj).mpr hp)
    | @step a b c hp hbc ih =>
      have hlt_bc : b < c := isAncestor_lt hbc
      have hb : b < pfx.length := Nat.lt_trans hlt_bc hj
      exact IsAncestor.step ((isParent_append_later_commits hlater hi hb).mpr hp) (ih hb hj)

-- ============================================================================
-- 3. `define.later-version` & `define.first-not-judged`: Reading Stop Boundary
-- ============================================================================

/-- True iff `f` triggers a reading stop (`define.later-version` + `define.lands-once`). -/
def isStopFile (files : List LandedFile) (f : LandedFile) : Prop :=
  ¬ isDuplicate files f ∧
  f.isGovOrUnderGov = true ∧
  ∃ cause, f.ownReading = OwnReading.notJudged cause

/--
`BeforeStop order idx`: `idx` lies strictly before any stopping file in `order`
(`define.later-version`).
-/
def BeforeStop (order : List LandedFile) (idx : Nat) : Prop :=
  idx < order.length ∧
  ∀ (k : Nat) (hk : k < order.length), k ≤ idx → ¬ isStopFile order order[k]

/--
Theorem 11 (`define.lands-once` never stops reading):
A duplicate-id file never triggers a reading stop, even if it lies under
`events/governance` and carries an unknown `rules-version`.
-/
theorem duplicate_never_stops {files : List LandedFile} {f : LandedFile}
    (hdup : isDuplicate files f) : ¬ isStopFile files f := by
  rintro ⟨hnotdup, _, _⟩
  exact hnotdup hdup

/--
Theorem 12 (`define.later-version` suffix cutoff):
If a non-duplicate file at index `k` stops the reading, then neither `k` nor any
file landing after `k` is judged.
-/
theorem stop_blocks_self_and_suffix {order : List LandedFile} {k j : Nat}
    (hk : k < order.length) (hstop : isStopFile order order[k]) (hge : k ≤ j) :
    ¬ BeforeStop order j := by
  rintro ⟨_, hno⟩
  exact hno k hk hge hstop

/--
Theorem 13 (`define.first-not-judged` total halt):
If the first file (`k = 0`) stops the reading, no file in the record is judged.
-/
theorem first_stop_halts_all {order : List LandedFile}
    (h0 : 0 < order.length) (hstop : isStopFile order order[0]) (j : Nat) :
    ¬ BeforeStop order j :=
  stop_blocks_self_and_suffix h0 hstop (Nat.zero_le j)

/--
Theorem 14 (`define.later-version` prefix stability under later commits):
Appending strictly later commits never changes whether any index in the earlier
prefix lies before a reading stop.
-/
theorem beforeStop_append_later_commits {pfx tail : List LandedFile}
    (hlater : ∀ a ∈ pfx, ∀ b ∈ tail, a.commitIdx < b.commitIdx)
    {idx : Nat} (hidx : idx < pfx.length) :
    BeforeStop (pfx ++ tail) idx ↔ BeforeStop pfx idx := by
  have hidx' : idx < (pfx ++ tail).length := Nat.lt_of_lt_of_le hidx (by simp)
  constructor
  · rintro ⟨_, hno⟩
    refine ⟨hidx, ?_⟩
    intro k hk hle hstop
    have hk' : k < (pfx ++ tail).length := Nat.lt_of_lt_of_le hk (by simp)
    have hgk : (pfx ++ tail)[k]'hk' = pfx[k]'hk := List.getElem_append_left hk
    have hmem : pfx[k]'hk ∈ pfx := List.getElem_mem hk
    rcases hstop with ⟨hnd, hgov, hnj⟩
    apply hno k hk' hle
    rw [hgk]
    exact ⟨fun hd => hnd ((isDuplicate_append_later_commits hlater hmem).mp hd), hgov, hnj⟩
  · rintro ⟨_, hno⟩
    refine ⟨hidx', ?_⟩
    intro k hk' hle hstop
    have hk : k < pfx.length := Nat.lt_of_le_of_lt hle hidx
    have hgk : (pfx ++ tail)[k]'hk' = pfx[k]'hk := List.getElem_append_left hk
    have hmem : pfx[k]'hk ∈ pfx := List.getElem_mem hk
    rw [hgk] at hstop
    rcases hstop with ⟨hnd, hgov, hnj⟩
    apply hno k hk hle
    exact ⟨fun hd => hnd ((isDuplicate_append_later_commits hlater hmem).mpr hd), hgov, hnj⟩

end HailProofs.Kernel1
