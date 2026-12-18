import HailProofs.Basic

/-!
# Kernel 4: Asks, Decisions, One-Use Claims, Sessions, and Usage (`pass.asks`)

Pure Lean 4 (`Init` only) formal model and machine-checked safety proofs for
Stage 3 Area 3c Parts 2 & 3 (`rules-1.toml` `pass.asks`):

- **Part A (`define.turns`, `define.close-tie`):**
  - Turn order `(commit, turn)` irreflexivity & transitivity
  - Close-tie `clash` symmetry across all 8 resource classes (`ask`, `hail`,
    `principal`, `room`, `session`, `held`, `count`, `checkpoint`)
  - Mutual exclusion under ties (if two valid hails of one turn clash, NEITHER stands)
  - Void-before-tie non-interference (a hail with empty `things` never creates or breaks a tie)
- **Part B (`define.decision-does`, `define.decision-open`, `define.expires`, `define.claim`, `define.stop-does`):**
  - Expired & withdrawn asks permanently reject every `DECISION`
  - Closed asks enforce single-winner exclusivity (exact `supersedes = [current_decision]` required)
  - One-use `WILCO` claim permanently renders a `scope=once` decision unusable
  - Lapsed `EXPIRE` permanently renders a `scope=once` decision unusable and ends any `STOP` lift
  - `scope=standing` decisions never lapse via `EXPIRE`
- **Part C (`define.sessions-there`, `define.session-does`, `define.session-matter`, `define.session-ends-with`):**
  - Inductive preservation of matter-claim mutual exclusion (`HoldsExclusive`),
    running/ended disjointness (`RunningEndedDisjoint`), and unique session IDs
    across `START`, `CLAIM`, `RELEASE`, `END`/`FORCED END`, and `gov_ends` trimming
  - Permanent spentness of ended session IDs (monotonicity of `ended`)
  - Exact session-cap enforcement & removed-bot full termination under `gov_ends`
- **Part D (`define.usage-adds`):**
  - Cumulative delta conservation (`was + delta = now` when `was ≤ now`),
    exact `counter-reset` characterization (`now < was`), and `delta`-mode invariance

## Proof Provenance
- **Kind 1 (direct-execution in `Oracle.lean`):** `turnBefore` (called by `Oracle.turnBeforeIdx`
  and `Oracle.govEnds`), `CloseThing` & `clash` (called by `Oracle.thingsOf` and `Oracle.closeRival`),
  and `usageDelta` (called by `Oracle.projectUsage`).
- **Kind 2 (bridged to `Oracle.lean` in `OracleRefinement.lean`):** `oracle_closeRival_some_of_clash`,
  `oracle_fStartRoom_iff_lt_cap`, `oracle_fStartRoom_false_at_cap`, `oracle_claimed_decision_unusable`,
  `oracle_lapsed_decision_unusable`, `oracle_closed_terminal_ask_rejects_decision`, plus
  constructive end-to-end witnesses (`witness_kernel4_wilco_exclusive`,
  `witness_kernel4_session_claim_exclusive`, `witness_kernel4_usage_cumulative_and_reset`).
- **Kind 3 (standalone model proofs — NOT proven linked to `Oracle.lean`):** `thingsClash`,
  `inTurnTie`, `decisionOpenOk`, `decUsable`, `decCanExpire`, `askLiftsStop`, and the
  session state-machine model (`BotSessionsInv`, `HoldsExclusive`, `applyStart`, `applyClaim`,
  `applyRelease`, `applyEnd`, `applyGovTrim`). Executable conformance of `Oracle.lean`'s
  `applyAskDoes`, `govEnds`, `fSessionMatter`, and `asksAt` rests on the 616 held record
  vectors (`modelled-rules.toml`, out of 786) and the Kind 2 witnesses.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace HailProofs.Kernel4

-- ============================================================================
-- Part A: Turn Order & Close-Tie Symmetry (`define.turns`, `define.close-tie`)
-- ============================================================================

/-- Turn-before strict order `(c₁, t₁) < (c₂, t₂)` (`define.turns`). -/
def turnBefore (a b : Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Theorem 1 (`define.turns` irreflexivity): No turn precedes itself. -/
theorem turnBefore_irrefl (a : Nat × Nat) : turnBefore a a = false := by
  simp [turnBefore]

/-- Theorem 2 (`define.turns` transitivity): `turnBefore` is strictly transitive. -/
theorem turnBefore_trans {a b c : Nat × Nat}
    (hab : turnBefore a b = true) (hbc : turnBefore b c = true) :
    turnBefore a c = true := by
  simp only [turnBefore, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨e1, h2⟩ <;> rcases hbc with h3 | ⟨e2, h4⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨e1.trans e2, by omega⟩

/-- The 8 contested resource tags of `define.close-tie`. -/
inductive CloseThing where
  | ask (ref : String)
  | hail (ref : String)
  | principal (marker : String)
  | room (bot : String)
  | session (bot sid mode : String)
  | held (bot matter : String)
  | count (bot sid : String)
  | checkpoint (ref : String)
  deriving DecidableEq, Repr

/-- `define.close-tie` clash relation (`record.py` `clash`). -/
def clash (mine theirs : CloseThing) : Bool :=
  match mine, theirs with
  | .principal m₁, .principal m₂ => m₁ != m₂
  | .session b₁ s₁ m₁, .session b₂ s₂ m₂ => b₁ == b₂ && s₁ == s₂ && m₁ != m₂
  | a, b => a == b

private theorem strBeq_comm (a b : String) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : b ≠ a := Ne.symm h
    simp [beq_false_of_ne h, beq_false_of_ne hne]

/-- Theorem 3 (`define.close-tie` symmetry): `clash` is unconditionally symmetric. -/
theorem clash_symm (a b : CloseThing) : clash a b = clash b a := by
  cases a <;> cases b <;> simp only [clash, bne]
  all_goals try rfl
  all_goals try (apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact eq_comm)
  · rename_i m1 m2; rw [strBeq_comm m1 m2]
  · rename_i b1 s1 m1 b2 s2 m2
    rw [strBeq_comm b1 b2, strBeq_comm s1 s2, strBeq_comm m1 m2]

/-- Theorem 4 (`define.close-tie` principal presence): `AWAY` and `BACK` clash; two identical markers do not. -/
theorem clash_principal_away_back :
    clash (.principal "AWAY") (.principal "BACK") = true ∧
    clash (.principal "AWAY") (.principal "AWAY") = false ∧
    clash (.principal "BACK") (.principal "BACK") = false := by
  decide

/-- Theorem 5 (`define.close-tie` session end vs use): Ending a session clashes with using it, never with another end. -/
theorem clash_session_end_use (bot sid : String) :
    clash (.session bot sid "end") (.session bot sid "use") = true ∧
    clash (.session bot sid "end") (.session bot sid "end") = false ∧
    clash (.session bot sid "use") (.session bot sid "use") = false := by
  simp [clash]

/-- Theorem 6 (`define.close-tie` two STARTs): Two `START`s of one bot in one turn always clash on `room`. -/
theorem clash_room_same_bot (bot : String) :
    clash (.room bot) (.room bot) = true := by
  simp [clash]

/-- A hail evaluated within one turn, carrying its index and plain-valid `CloseThing` list
    (empty iff it failed a pre-tie fact or changes no contested thing). -/
structure TurnCandidate where
  idx : Nat
  things : List CloseThing
  deriving DecidableEq, Repr

/-- Whether two lists of `CloseThing`s share a clashing pair. -/
def thingsClash (xs ys : List CloseThing) : Bool :=
  xs.any fun x => ys.any fun y => clash x y

theorem thingsClash_symm (xs ys : List CloseThing) :
    thingsClash xs ys = thingsClash ys xs := by
  cases h : thingsClash xs ys with
  | true =>
    symm
    simp only [thingsClash, List.any_eq_true] at h ⊢
    rcases h with ⟨x, hx, y, hy, hc⟩
    exact ⟨y, hy, x, hx, by rw [clash_symm]; exact hc⟩
  | false =>
    symm
    cases h2 : thingsClash ys xs with
    | false => rfl
    | true =>
      simp only [thingsClash, List.any_eq_true] at h2
      rcases h2 with ⟨y, hy, x, hx, hc⟩
      have : thingsClash xs ys = true := by
        simp only [thingsClash, List.any_eq_true]
        exact ⟨x, hx, y, hy, by rw [clash_symm]; exact hc⟩
      rw [this] at h
      exact Bool.noConfusion h

/-- Whether candidate `c` has a clashing rival in `turn` (`define.close-tie`). -/
def inTurnTie (turn : List TurnCandidate) (c : TurnCandidate) : Bool :=
  turn.any fun other => other.idx != c.idx && thingsClash c.things other.things

/--
Theorem 7 (`define.close-tie` mutual exclusion):
If two distinct candidates `c₁, c₂ ∈ turn` (`c₁.idx ≠ c₂.idx`) have clashing things,
BOTH are in a tie — NEITHER stands, regardless of path order!
-/
theorem close_tie_symmetric {turn : List TurnCandidate} {c₁ c₂ : TurnCandidate}
    (h₁ : c₁ ∈ turn) (h₂ : c₂ ∈ turn) (hne : c₁.idx ≠ c₂.idx)
    (hclash : thingsClash c₁.things c₂.things = true) :
    inTurnTie turn c₁ = true ∧ inTurnTie turn c₂ = true := by
  constructor
  · simp only [inTurnTie, List.any_eq_true, Bool.and_eq_true, bne_iff_ne]
    exact ⟨c₂, h₂, Ne.symm hne, hclash⟩
  · simp only [inTurnTie, List.any_eq_true, Bool.and_eq_true, bne_iff_ne]
    exact ⟨c₁, h₁, hne, by rw [thingsClash_symm]; exact hclash⟩

/--
Theorem 8 (`define.close-tie` void-before-tie non-interference):
A hail failing a pre-tie fact (`bad.things = []`) NEVER creates or breaks a turn-tie
for any other hail in the turn.
-/
theorem close_tie_void_noninterference {turn : List TurnCandidate}
    {bad c : TurnCandidate} (hbad : bad.things = []) :
    inTurnTie (bad :: turn) c = inTurnTie turn c := by
  simp only [inTurnTie, List.any_cons, hbad]
  have hnc : thingsClash c.things [] = false := by
    simp [thingsClash]
  simp [hnc]

-- ============================================================================
-- Part B: Ask / Decision / One-Use `WILCO` / `EXPIRE` / `STOP` Safety
-- ============================================================================

inductive AskStatus where
  | openAsk
  | closed
  | expired
  | withdrawn
  deriving DecidableEq, Repr

structure AskState where
  status : AskStatus
  decision : Option String
  taker : Option String
  deriving DecidableEq, Repr

structure DecState where
  ask : String
  scopeOnce : Bool
  allows : Bool
  isYes : Bool
  claim : Option String
  lapsed : Bool
  deriving DecidableEq, Repr

/-- `define.decision-open`: ask is open or closed, and `supersedes` names the decision in force iff one exists. -/
def decisionOpenOk (a : AskState) (sup : List String) : Bool :=
  (a.status == .openAsk || a.status == .closed) &&
  match a.decision with
  | some d => sup == [d]
  | none => sup.isEmpty

/-- `define.expires`, `define.claim-open`: decision is in force for its ask, allows, not lapsed, not claimed. -/
def decUsable (asks : String → Option AskState) (decs : String → Option DecState) (dRef : String) : Bool :=
  match decs dRef with
  | none => false
  | some d =>
    match asks d.ask with
    | none => false
    | some a =>
      a.decision == some dRef && d.allows && !d.lapsed && d.claim.isNone

/-- Whether a decision can lapse via `EXPIRE` (`define.expires`). -/
def decCanExpire (asks : String → Option AskState) (decs : String → Option DecState) (dRef : String) : Bool :=
  match decs dRef with
  | none => false
  | some d => decUsable asks decs dRef && d.scopeOnce

/-- Whether an `allow-once` ask currently lifts the `STOP`s in its `re` (`define.stop-does`). -/
def askLiftsStop (a : AskState) (decs : String → Option DecState) (isAllowOnce : Bool) : Bool :=
  if !isAllowOnce then false
  else
    match a.decision with
    | none => false
    | some dRef =>
      match decs dRef with
      | none => false
      | some d => d.isYes && !d.lapsed

/-- Theorem 9 (`define.decision-open` expiry finality): An expired ask rejects EVERY `DECISION`. -/
theorem expired_ask_no_decision (a : AskState) (h : a.status = .expired) (sup : List String) :
    decisionOpenOk a sup = false := by
  simp [decisionOpenOk, h]

/-- Theorem 10 (`define.decision-open` withdrawal finality): A withdrawn ask rejects EVERY `DECISION`. -/
theorem withdrawn_ask_no_decision (a : AskState) (h : a.status = .withdrawn) (sup : List String) :
    decisionOpenOk a sup = false := by
  simp [decisionOpenOk, h]

/--
Theorem 11 (`define.decision-open` single-winner exclusivity):
When an ask is closed with decision `d`, a subsequent `DECISION` passes `decision-open`
if and only if it explicitly supersedes `[d]` — two decisions never stand side by side.
-/
theorem closed_ask_requires_supersedes {a : AskState} {d : String}
    (hs : a.status = .closed) (hd : a.decision = some d) (sup : List String) :
    decisionOpenOk a sup = true ↔ sup = [d] := by
  simp [decisionOpenOk, hs, hd]

/--
Theorem 12 (`define.claim-open` one-use `WILCO` exclusivity):
Once a decision has been claimed (`d.claim = some w`), `decUsable` is `false` —
no second `WILCO` can claim it and no `EXPIRE` can lapse it.
-/
theorem claimed_once_decision_unusable {asks : String → Option AskState}
    {decs : String → Option DecState} {dRef w : String} {d : DecState}
    (hd : decs dRef = some d) (hcl : d.claim = some w) :
    decUsable asks decs dRef = false ∧ decCanExpire asks decs dRef = false := by
  have hu : decUsable asks decs dRef = false := by
    unfold decUsable
    rw [hd]
    cases ha : asks d.ask <;> simp [ha, hcl]
  exact ⟨hu, by simp [decCanExpire, hd, hu]⟩

/--
Theorem 13 (`define.expires` & `define.stop-does` lapse irreversibility):
Once a decision has lapsed (`d.lapsed = true`), it is unusable for claims/expiry AND
no longer lifts any `STOP` whose `allow-once` ask holds it.
-/
theorem lapsed_decision_unusable_and_unlifts {asks : String → Option AskState}
    {decs : String → Option DecState} {dRef : String} {d : DecState} {a : AskState}
    (hd : decs dRef = some d) (hlap : d.lapsed = true) (hdec : a.decision = some dRef)
    (isAllowOnce : Bool) :
    decUsable asks decs dRef = false ∧
    askLiftsStop a decs isAllowOnce = false := by
  constructor
  · unfold decUsable
    rw [hd]
    cases ha : asks d.ask <;> simp [ha, hlap]
  · unfold askLiftsStop
    cases isAllowOnce <;> simp [hdec, hd, hlap]

/-- Theorem 14 (`define.expires` standing decisions): A `scope=standing` decision never lapses via `EXPIRE`. -/
theorem standing_decision_never_expires {asks : String → Option AskState}
    {decs : String → Option DecState} {dRef : String} {d : DecState}
    (hd : decs dRef = some d) (hst : d.scopeOnce = false) :
    decCanExpire asks decs dRef = false := by
  simp [decCanExpire, hd, hst]

-- ============================================================================
-- Part C: Sessions, Matter-Claim Mutual Exclusion, and `gov_ends` Cap
-- ============================================================================

structure RunningSession where
  sid : String
  holds : List String
  deriving DecidableEq, Repr

structure BotSessions where
  running : List RunningSession
  ended : List String
  deriving DecidableEq, Repr

def emptyBotSessions : BotSessions :=
  { running := [], ended := [] }

/-- No two distinct running sessions of one bot hold the same matter (`define.session-matter`). -/
def HoldsExclusive (bs : BotSessions) : Prop :=
  ∀ s₁ ∈ bs.running, ∀ s₂ ∈ bs.running, s₁.sid ≠ s₂.sid →
    ∀ m ∈ s₁.holds, m ∉ s₂.holds

/-- No session ID is simultaneously running and ended (`define.start-new`, `define.session-does`). -/
def RunningEndedDisjoint (bs : BotSessions) : Prop :=
  ∀ s ∈ bs.running, s.sid ∉ bs.ended

/-- Every running session of the bot has a distinct session ID. -/
def RunningUniqueSid (bs : BotSessions) : Prop :=
  (bs.running.map (·.sid)).Nodup

/-- Combined session state invariant for one bot. -/
structure BotSessionsInv (bs : BotSessions) : Prop where
  holdsExcl : HoldsExclusive bs
  disjoint : RunningEndedDisjoint bs
  uniqueSid : RunningUniqueSid bs

theorem emptyBotSessions_inv : BotSessionsInv emptyBotSessions :=
  { holdsExcl := fun _ h => nomatch h
    disjoint := fun _ h => nomatch h
    uniqueSid := List.nodup_nil }

/-- Guard for `rule.start` (`start-new` + `start-room`). -/
def canStartSession (bs : BotSessions) (cap : Nat) (sid : String) : Bool :=
  !(bs.running.any (fun s => s.sid == sid)) &&
  !(bs.ended.contains sid) &&
  bs.running.length < cap

/-- Apply a valid `START` (`define.session-does`). -/
def applyStart (bs : BotSessions) (sid : String) : BotSessions :=
  { bs with running := bs.running ++ [{ sid := sid, holds := [] }] }

/-- Guard for `rule.session` `CLAIM` (`session-runs` + `session-matter`). -/
def canClaimMatter (bs : BotSessions) (sid matter : String) : Bool :=
  bs.running.any (fun s => s.sid == sid) &&
  !(bs.running.any (fun s => s.sid != sid && s.holds.contains matter))

/-- Apply a valid `CLAIM` (`define.session-does`). -/
def applyClaim (bs : BotSessions) (sid matter : String) : BotSessions :=
  { bs with
    running := bs.running.map fun s =>
      if s.sid == sid then
        if s.holds.contains matter then s else { s with holds := s.holds ++ [matter] }
      else s }

/-- Apply a `RELEASE` (`define.session-does`). -/
def applyRelease (bs : BotSessions) (sid matter : String) : BotSessions :=
  { bs with
    running := bs.running.map fun s =>
      if s.sid == sid then { s with holds := s.holds.filter (· != matter) }
      else s }

/-- Apply an `END` or `FORCED END` (`define.session-does`). -/
def applyEnd (bs : BotSessions) (sid : String) : BotSessions :=
  let kept := bs.running.filter (fun s => s.sid != sid)
  let stopped := bs.running.filter (fun s => s.sid == sid)
  { running := kept, ended := bs.ended ++ stopped.map (·.sid) }

/-- Apply `define.session-ends-with` (`gov_ends`), keeping the earliest `cap` running sessions
    (already ordered by `(commit, turn)` of `START`) and moving the rest to `ended`. -/
def applyGovTrim (bs : BotSessions) (cap : Nat) : BotSessions :=
  let kept := bs.running.take cap
  let dropped := bs.running.drop cap
  { running := kept, ended := bs.ended ++ dropped.map (·.sid) }

/-- Theorem 15 (`define.start-new` permanent spentness): An ended session ID can NEVER be started again. -/
theorem ended_session_never_restarts (bs : BotSessions) (cap : Nat) {sid : String}
    (hended : sid ∈ bs.ended) :
    canStartSession bs cap sid = false := by
  unfold canStartSession
  have hc : bs.ended.contains sid = true := List.contains_iff_mem.mpr hended
  rw [hc]
  simp

/-- Theorem 16 (`START` preserves `BotSessionsInv` and keeps `ended` unchanged). -/
theorem applyStart_preserves_inv {bs : BotSessions} (hinv : BotSessionsInv bs)
    {cap : Nat} {sid : String} (hcan : canStartSession bs cap sid = true) :
    BotSessionsInv (applyStart bs sid) ∧ ∀ e ∈ bs.ended, e ∈ (applyStart bs sid).ended := by
  simp only [canStartSession, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    beq_iff_eq, decide_eq_true_eq] at hcan
  rcases hcan with ⟨⟨hnotRun, hnotEndB⟩, _⟩
  have hnotEnd : sid ∉ bs.ended := fun hm => by
    have hc := List.contains_iff_mem.mpr hm
    rw [hc] at hnotEndB
    exact Bool.noConfusion hnotEndB
  have hnotInMap : sid ∉ bs.running.map (·.sid) := by
    intro hm
    rcases List.mem_map.mp hm with ⟨s, hs, rfl⟩
    exact hnotRun s hs rfl
  refine ⟨⟨?_, ?_, ?_⟩, fun e he => he⟩
  · -- HoldsExclusive
    intro s₁ hs₁ s₂ hs₂ hne m hm₁ hm₂
    simp only [applyStart, List.mem_append, List.mem_singleton] at hs₁ hs₂
    rcases hs₁ with h1 | rfl
    · rcases hs₂ with h2 | rfl
      · exact hinv.holdsExcl s₁ h1 s₂ h2 hne m hm₁ hm₂
      · exact nomatch hm₂
    · exact nomatch hm₁
  · -- RunningEndedDisjoint
    intro s hs
    simp only [applyStart, List.mem_append, List.mem_singleton] at hs ⊢
    rcases hs with h1 | rfl
    · exact hinv.disjoint s h1
    · exact hnotEnd
  · -- RunningUniqueSid
    simp only [RunningUniqueSid, applyStart, List.map_append, List.map_singleton]
    rw [List.nodup_append]
    refine ⟨hinv.uniqueSid, by simp, ?_⟩
    intro x hx y hy heq
    simp only [List.mem_singleton] at hy
    subst hy; subst heq
    exact hnotInMap hx

/-- Theorem 17 (`CLAIM` preserves `BotSessionsInv` — matter-claim mutual exclusion!). -/
theorem applyClaim_preserves_inv {bs : BotSessions} (hinv : BotSessionsInv bs)
    {sid matter : String} (hcan : canClaimMatter bs sid matter = true) :
    BotSessionsInv (applyClaim bs sid matter) ∧ ∀ e ∈ bs.ended, e ∈ (applyClaim bs sid matter).ended := by
  simp only [canClaimMatter, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hcan
  have hnoOther : ∀ s ∈ bs.running, s.sid ≠ sid → matter ∉ s.holds := by
    intro s hs hne hm
    have hnot := hcan.2 s hs
    have h1 : (s.sid != sid) = true := bne_iff_ne.mpr hne
    have h2 : s.holds.contains matter = true := List.contains_iff_mem.mpr hm
    exact hnot ⟨h1, h2⟩
  have hsidSame : ∀ s : RunningSession,
      (if s.sid == sid then
        if s.holds.contains matter then s else { s with holds := s.holds ++ [matter] }
      else s).sid = s.sid := by
    intro s
    by_cases h1 : (s.sid == sid) = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : matter ∈ s.holds <;> simp [h2]
    · simp [h1]
  refine ⟨⟨?_, ?_, ?_⟩, fun e he => he⟩
  · -- HoldsExclusive
    intro s₁ hs₁ s₂ hs₂ hne m hm₁ hm₂
    simp only [applyClaim, List.mem_map] at hs₁ hs₂
    rcases hs₁ with ⟨r₁, hr₁, rfl⟩
    rcases hs₂ with ⟨r₂, hr₂, rfl⟩
    rw [hsidSame r₁, hsidSame r₂] at hne
    by_cases h1eq : r₁.sid = sid
    · have h2ne : r₂.sid ≠ sid := fun h2 => hne (h1eq.trans h2.symm)
      have h2f : (r₂.sid == sid) = false := beq_false_of_ne h2ne
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hm₂
      have h1t : (r₁.sid == sid) = true := beq_iff_eq.mpr h1eq
      simp only [h1t, ↓reduceIte] at hm₁
      split at hm₁
      · exact hinv.holdsExcl r₁ hr₁ r₂ hr₂ hne m hm₁ hm₂
      · simp only [List.mem_append, List.mem_singleton] at hm₁
        rcases hm₁ with hm₁old | rfl
        · exact hinv.holdsExcl r₁ hr₁ r₂ hr₂ hne m hm₁old hm₂
        · exact hnoOther r₂ hr₂ h2ne hm₂
    · have h1f : (r₁.sid == sid) = false := beq_false_of_ne h1eq
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hm₁
      by_cases h2eq : r₂.sid = sid
      · have h2t : (r₂.sid == sid) = true := beq_iff_eq.mpr h2eq
        simp only [h2t, ↓reduceIte] at hm₂
        split at hm₂
        · exact hinv.holdsExcl r₁ hr₁ r₂ hr₂ hne m hm₁ hm₂
        · simp only [List.mem_append, List.mem_singleton] at hm₂
          rcases hm₂ with hm₂old | rfl
          · exact hinv.holdsExcl r₁ hr₁ r₂ hr₂ hne m hm₁ hm₂old
          · exact hnoOther r₁ hr₁ h1eq hm₁
      · have h2f : (r₂.sid == sid) = false := beq_false_of_ne h2eq
        simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hm₂
        exact hinv.holdsExcl r₁ hr₁ r₂ hr₂ hne m hm₁ hm₂
  · -- RunningEndedDisjoint
    intro s hs
    simp only [applyClaim, List.mem_map] at hs ⊢
    rcases hs with ⟨r, hr, rfl⟩
    rw [hsidSame r]
    exact hinv.disjoint r hr
  · -- RunningUniqueSid
    simp only [RunningUniqueSid, applyClaim, List.map_map]
    have hcomp : ((fun s : RunningSession => s.sid) ∘
        fun s => if s.sid == sid then
          if s.holds.contains matter then s else { s with holds := s.holds ++ [matter] }
        else s) = (fun s : RunningSession => s.sid) := by
      funext s; exact hsidSame s
    rw [hcomp]
    exact hinv.uniqueSid

/-- Theorem 18 (`RELEASE` preserves `BotSessionsInv` and keeps `ended` unchanged). -/
theorem applyRelease_preserves_inv {bs : BotSessions} (hinv : BotSessionsInv bs)
    (sid matter : String) :
    BotSessionsInv (applyRelease bs sid matter) ∧ ∀ e ∈ bs.ended, e ∈ (applyRelease bs sid matter).ended := by
  have hsidSame : ∀ s : RunningSession,
      (if s.sid == sid then { s with holds := s.holds.filter (· != matter) } else s).sid = s.sid := by
    intro s; split <;> rfl
  have hholdsSub : ∀ (s : RunningSession) (m : String),
      m ∈ (if s.sid == sid then { s with holds := s.holds.filter (· != matter) } else s).holds →
      m ∈ s.holds := by
    intro s m hm
    split at hm
    · exact (List.mem_filter.mp hm).1
    · exact hm
  refine ⟨⟨?_, ?_, ?_⟩, fun e he => he⟩
  · intro s₁ hs₁ s₂ hs₂ hne m hm₁ hm₂
    simp only [applyRelease, List.mem_map] at hs₁ hs₂
    rcases hs₁ with ⟨r₁, hr₁, rfl⟩
    rcases hs₂ with ⟨r₂, hr₂, rfl⟩
    rw [hsidSame r₁, hsidSame r₂] at hne
    exact hinv.holdsExcl r₁ hr₁ r₂ hr₂ hne m (hholdsSub r₁ m hm₁) (hholdsSub r₂ m hm₂)
  · intro s hs
    simp only [applyRelease, List.mem_map] at hs ⊢
    rcases hs with ⟨r, hr, rfl⟩
    rw [hsidSame r]
    exact hinv.disjoint r hr
  · simp only [RunningUniqueSid, applyRelease, List.map_map]
    have hcomp : ((fun s : RunningSession => s.sid) ∘
        fun s => if s.sid == sid then { s with holds := s.holds.filter (· != matter) } else s) =
        (fun s : RunningSession => s.sid) := by
      funext s; exact hsidSame s
    rw [hcomp]
    exact hinv.uniqueSid

/-- Theorem 19 (`END` / `FORCED END` preserves `BotSessionsInv` and grows `ended` monotonically). -/
theorem applyEnd_preserves_inv {bs : BotSessions} (hinv : BotSessionsInv bs) (sid : String) :
    BotSessionsInv (applyEnd bs sid) ∧ ∀ e ∈ bs.ended, e ∈ (applyEnd bs sid).ended := by
  refine ⟨⟨?_, ?_, ?_⟩, fun e he => List.mem_append_left _ he⟩
  · intro s₁ hs₁ s₂ hs₂ hne m hm₁ hm₂
    simp only [applyEnd, List.mem_filter] at hs₁ hs₂
    exact hinv.holdsExcl s₁ hs₁.1 s₂ hs₂.1 hne m hm₁ hm₂
  · intro s hs hmem
    simp only [applyEnd, List.mem_filter, bne_iff_ne, List.mem_append, List.mem_map] at hs hmem
    rcases hmem with hold | ⟨r, hr, hreq⟩
    · exact hinv.disjoint s hs.1 hold
    · simp only [beq_iff_eq] at hr
      exact hs.2 (hreq.symm.trans hr.2)
  · simp only [RunningUniqueSid, applyEnd]
    have hsub : List.Sublist (bs.running.filter (fun s => s.sid != sid)) bs.running :=
      List.filter_sublist
    exact hinv.uniqueSid.sublist (hsub.map (·.sid))

/--
Theorem 20 (`define.session-ends-with` / `gov_ends` safety & cap enforcement):
Trimming a bot's running sessions to `cap` at a governing commit boundary:
1. Preserves `BotSessionsInv` (including `HoldsExclusive`, `RunningEndedDisjoint`, `RunningUniqueSid`),
2. Enforces `(applyGovTrim bs cap).running.length ≤ cap`,
3. Grows `ended` monotonically (`bs.ended ⊆ (applyGovTrim bs cap).ended`), and
4. Empties all running sessions when `cap = 0` (bot removed from governing state).
-/
theorem applyGovTrim_sound {bs : BotSessions} (hinv : BotSessionsInv bs) (cap : Nat) :
    BotSessionsInv (applyGovTrim bs cap) ∧
    (applyGovTrim bs cap).running.length ≤ cap ∧
    (∀ e ∈ bs.ended, e ∈ (applyGovTrim bs cap).ended) := by
  have hsplit : bs.running.take cap ++ bs.running.drop cap = bs.running := List.take_append_drop cap bs.running
  have hnodupSplit : (bs.running.take cap |>.map (·.sid)).Nodup ∧
      (bs.running.drop cap |>.map (·.sid)).Nodup ∧
      ∀ a ∈ (bs.running.take cap).map (·.sid), ∀ b ∈ (bs.running.drop cap).map (·.sid), a ≠ b := by
    have hnd : (bs.running.map (·.sid)).Nodup := hinv.uniqueSid
    rw [← hsplit, List.map_append, List.nodup_append] at hnd
    exact hnd
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun e he => List.mem_append_left _ he⟩
  · -- HoldsExclusive
    intro s₁ hs₁ s₂ hs₂ hne m hm₁ hm₂
    exact hinv.holdsExcl s₁ (List.mem_of_mem_take hs₁) s₂ (List.mem_of_mem_take hs₂) hne m hm₁ hm₂
  · -- RunningEndedDisjoint
    intro s hs hmem
    simp only [applyGovTrim, List.mem_append, List.mem_map] at hs hmem
    rcases hmem with hold | ⟨r, hr, hreq⟩
    · exact hinv.disjoint s (List.mem_of_mem_take hs) hold
    · exact hnodupSplit.2.2 s.sid (List.mem_map.mpr ⟨s, hs, rfl⟩) r.sid (List.mem_map.mpr ⟨r, hr, rfl⟩) hreq.symm
  · -- RunningUniqueSid
    exact hnodupSplit.1
  · -- length ≤ cap
    simp only [applyGovTrim, List.length_take]
    exact Nat.min_le_left cap bs.running.length

/-- Corollary 20b: Removing a bot from the governing state (`cap = 0`) ends all of its running sessions. -/
theorem applyGovTrim_zero_empty (bs : BotSessions) :
    (applyGovTrim bs 0).running = [] := by
  simp [applyGovTrim]

-- ============================================================================
-- Part D: Usage Cumulative Delta Accounting (`define.usage-adds`)
-- ============================================================================

/-- Compute `(added, counterReset)` for one counter of one `USAGE` checkpoint (`define.usage-adds`). -/
def usageDelta (isCumulative : Bool) (was now : Nat) : Nat × Bool :=
  if isCumulative then
    if now < was then (now, true) else (now - was, false)
  else
    (now, false)

/-- Theorem 21 (`define.usage-adds` reset characterization): `counter-reset` fires iff `now < was`. -/
theorem usageDelta_reset_iff (was now : Nat) :
    (usageDelta true was now).2 = true ↔ now < was := by
  unfold usageDelta
  by_cases h : now < was <;> simp [h]

/-- Theorem 22 (`define.usage-adds` cumulative conservation): When monotonic (`was ≤ now`), `was + delta = now`. -/
theorem usageDelta_cumulative_conservation {was now : Nat} (hle : was ≤ now) :
    was + (usageDelta true was now).1 = now ∧ (usageDelta true was now).2 = false := by
  have hnot : ¬ now < was := Nat.not_lt.mpr hle
  simp [usageDelta, hnot]
  omega

/-- Theorem 23 (`define.usage-adds` delta mode): `delta` checkpoints always add `now` and never set `counter-reset`. -/
theorem usageDelta_delta_mode (was now : Nat) :
    usageDelta false was now = (now, false) := rfl

end HailProofs.Kernel4
