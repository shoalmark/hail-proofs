import HailProofs.Basic
import HailProofs.Json
import HailProofs.Kernel1Landing
import HailProofs.Kernel2Governance
import HailProofs.Kernel3Matters
import HailProofs.Kernel4AsksAndSessions

/-!
# Pure Lean 4 Executable Replay Oracle for `hail/2` (`rules-version = 1`)

Implements the record-level state machine of joined `rules-1.toml` for Areas 1, 2,
and 3 (88 modelled rules in `modelled-rules.toml`, plus `amendment-filers-and-cap`;
Areas 4 and 5 are not modelled yet):
- Pass 0: `define.lands-once` (executing `Kernel1.isIdHolderBool`), `define.landing`,
  `define.ancestors`, `define.later-version` (`Kernel1.isStopFile`), `define.first-not-judged`
- Genesis & Pin: `rule.genesis`, `define.pin`
- Pass 1: `pass.governance` & `rule.governance` (all 12 facts + same-commit tie lookahead)
- Pass 2: `pass.self`, `rule.self` (all 13 facts + same-commit tie lookahead),
  `define.revocation`, `define.falls`
- Pass 3: `pass.hails`, `rule.cover` (all 4 facts), `define.vouched`, `define.cover-falls`
- Pass 4: `pass.matters`, `rule.matter` (all 8 facts), `define.matters-there`,
  `define.matter-does`, `define.grant-in-force`

Zero external dependencies (`Init` only), zero `sorry`, zero `unsafe`, zero `partial`.
Single-hail syntax parsing (`body.py`) and cryptographic SSHSIG verification (`sig.py`)
are supplied as structured JSON inputs; all record-level state transitions, tie rules,
revocation propagation, cover falls, and matter DAG checks run inside this compiled Lean 4 binary.
-/

namespace HailProofs.Oracle

open HailProofs
open HailProofs.Json

-- ============================================================================
-- 1. Input Data Types
-- ============================================================================

/-- Public key as written in a governing or self-governance body, paired with its
    canonical key identity (`define.key-unique`) and full key with application
    (`define.key-of-a-block`). -/
structure KeyVal where
  text : String
  keyId : KeyId
  fullKey : String
  deriving DecidableEq, Repr, BEq

structure KeyWithNs where
  key : KeyVal
  namespaces : List Namespace
  deriving DecidableEq, Repr, BEq

structure GrantEntry where
  act : String
  inTeams : Option (List String)
  untilMatter : Option String
  toPatterns : List String := []
  only : Option (List String) := none
  kinds : Option (List String) := none
  deriving DecidableEq, Repr, BEq

structure PersonEntry where
  name : String
  role : Option String
  standing : Option String
  teams : List String
  matters : Option (List String)
  firstKey : Option KeyWithNs
  grants : List GrantEntry
  seenBy : List String := []
  deriving DecidableEq, Repr, BEq

structure BotEntry where
  addr : String
  answeredBy : String
  signingKey : Option KeyWithNs
  grants : List GrantEntry
  kind : Option String := none
  sessions : Nat := 1
  hasGrantsKey : Bool := false
  deriving DecidableEq, Repr, BEq

structure TeamEntry where
  name : String
  filers : List String := []
  principal : Option String
  isAudit : Bool
  lead : Option String := none
  isOrg : Bool := false
  deriving DecidableEq, Repr, BEq

structure RetiredKeyEntry where
  name : String
  keyId : KeyId
  holder : Option String
  raw : Json
  deriving Repr

structure RevokedKeyEntry where
  name : String
  keyId : KeyId
  holder : Option String
  cuts : List String
  raw : Json
  deriving Repr

structure GovBody where
  kind : RecordKind
  signing : SigningMode
  hasRootKeys : Bool
  rootHolder : Option String
  rootKeys : List KeyVal
  people : List PersonEntry
  bots : List BotEntry
  teams : List TeamEntry
  retiredPeople : List (String × Json)
  retiredIdentities : List (String × Json)
  retiredKeys : List RetiredKeyEntry
  revokedKeys : List RevokedKeyEntry
  kinds : List (String × List String) := []
  deriving Repr

structure SelfBody where
  hasKeysTable : Bool
  hasRetiredKeysTable : Bool
  keys : List KeyWithNs
  retiredKeys : List RetiredKeyEntry
  intervals : List String
  deriving Repr

structure UsageBody where
  mode : String
  windowEnd : Option String
  models : List (String × List (String × Nat))
  deriving DecidableEq, Repr

structure VerifiedBlock where
  fullKey : String
  ns : String
  deriving DecidableEq, Repr, BEq

structure HailInput where
  path : String
  sha256 : String
  verdict : OwnReading
  readableId : Option String
  marker : Option String
  sender : String
  re : List String
  after : List String
  supersedes : List String
  blocks : List VerifiedBlock
  govBody : Option GovBody
  selfBody : Option SelfBody
  matter : Option String
  matterName : Option String
  matterTitle : Option String
  matterTeam : Option String
  matterParent : Option String
  matterServes : List String
  matterTags : List String
  matterStatus : Option String
  session : Option String := none
  toRaw : Option String := none
  isKnownMarker : Bool := true
  hasKind : Bool := false
  kind : Option String := none
  raisedBy : Option String := none
  decideBy : Option String := none
  dueBy : Option String := none
  writtenAt : Option String := none
  receipt : Option String := none
  options : List String := []
  forTeam : Option String := none
  answer : Option String := none
  scope : Option String := none
  takeUp : Option String := none
  handBack : Option String := none
  subjects : List String := []
  bot : Option String := none
  sessionHdr : Option String := none
  skills : List String := []
  usageBody : Option UsageBody := none
  deriving Repr

structure CommitInput where
  adds : List HailInput
  deriving Repr

structure PinInput where
  recordId : String
  rootKeys : Option (List String)
  deriving DecidableEq, Repr, BEq

structure HoldsQuery where
  who : String
  act : String
  to : String
  marker : Option String := none
  re : Option String := none
  deriving DecidableEq, Repr

structure RecordInput where
  complete : Bool
  pin : Option PinInput
  commits : List CommitInput
  holdsQueries : List HoldsQuery := []
  deriving Repr

-- ============================================================================
-- 2. Output Data Types (`define.replay-result`)
-- ============================================================================

structure HailResultRow where
  id : String
  path : Option String
  sha256 : String
  marker : Option String
  result : String
  code : Option String
  fact : Option String
  byId : Option String
  cover : Option String
  signer : Option String
  keys : Option (List String)
  rules : List String := []
  deriving DecidableEq, Repr

structure ActiveKeyRow where
  holder : String
  publicKey : String
  namespaces : List String
  deriving DecidableEq, Repr

structure MatterRow where
  id : String
  sha256 : String
  name : String
  title : String
  team : Option String
  parent : Option String
  serves : List String
  tags : List String
  status : String
  deriving DecidableEq, Repr

structure AskRow where
  id : String
  sha256 : String
  state : String
  decision : Option String
  claim : Option String
  lapsed : Bool
  taker : Option String
  deriving DecidableEq, Repr

structure StopRow where
  id : String
  sha256 : String
  deriving DecidableEq, Repr

structure OwedRow where
  id : String
  sha256 : String
  byWho : String
  what : String
  deriving DecidableEq, Repr

structure SessionRow where
  bot : String
  session : String
  id : String
  sha256 : String
  holds : List String
  deriving DecidableEq, Repr

structure UsageRow where
  id : String
  sha256 : String
  bot : String
  session : String
  byWho : String
  mode : String
  matter : Option String
  re : List String
  atTime : String
  adds : List (String × List (String × Nat))
  marks : List String
  deriving DecidableEq, Repr

inductive ReplayOutput where
  | halt (code : String) (fact : String)
  | read
      (recordId : String)
      (head : String)
      (hails : List HailResultRow)
      (own : List (String × String))
      (keys : List ActiveKeyRow)
      (matters : List MatterRow)
      (asks : List AskRow)
      (stops : List StopRow)
      (away : Bool)
      (owed : List OwedRow)
      (sessions : List SessionRow)
      (usage : List UsageRow)
      (holdsResults : List Bool)
  deriving DecidableEq, Repr

-- ============================================================================
-- 3. Small Pure Helpers
-- ============================================================================

def nsToStr : Namespace → String
  | .hail => "hail"
  | .hailDecision => "hail-decision"
  | .hailGovernance => "hail-governance"

def allNamespaces : List Namespace :=
  [.hail, .hailDecision, .hailGovernance]

def listStartsWith {α : Type} [BEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, x :: xs => p == x && listStartsWith ps xs

def strStartsWith (s pfx : String) : Bool :=
  listStartsWith pfx.toList s.toList

def isPersonAddr (addr : String) : Bool :=
  strStartsWith addr "person."

def personNameOf (addr : String) : String :=
  String.ofList (addr.toList.drop 7)

def teamPrefixOf (addr : String) : String :=
  String.ofList (addr.toList.takeWhile (· != '.'))

def takeRight (n : Nat) (s : String) : String :=
  let cs := s.toList
  String.ofList (cs.drop (cs.length - n))

def splitFirstSlash (s : String) : Option (String × String) :=
  let cs := s.toList
  let before := cs.takeWhile (· != '/')
  let rest := cs.drop before.length
  match rest with
  | '/' :: tail => some (String.ofList before, String.ofList tail)
  | _ => none

def parseHailRef (s : String) : Option HailRef :=
  let cs := s.toList
  let before := cs.takeWhile (· != ' ')
  let rest := cs.drop before.length
  match rest with
  | ' ' :: tail =>
    if before.isEmpty || tail.isEmpty then none
    else some { id := String.ofList before, hash := String.ofList tail }
  | _ => none

def dedupStrings (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def lookupAssoc {α : Type} (xs : List (String × α)) (k : String) : Option α :=
  match xs.find? (fun p => p.1 == k) with
  | some (_, v) => some v
  | none => none

def lookupNat {α : Type} (xs : List (Nat × α)) (k : Nat) : Option α :=
  match xs.find? (fun p => p.1 == k) with
  | some (_, v) => some v
  | none => none

def upsertNat {α : Type} (xs : List (Nat × α)) (k : Nat) (v : α) : List (Nat × α) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' == k then (k, v) :: rest
    else (k', v') :: upsertNat rest k v

def removeNat {α : Type} (xs : List (Nat × α)) (k : Nat) : List (Nat × α) :=
  xs.filter (fun p => p.1 != k)

def upsertStr {α : Type} (xs : List (String × α)) (k : String) (v : α) : List (String × α) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' == k then (k, v) :: rest
    else (k', v') :: upsertStr rest k v

def ownReadingCode : OwnReading → Option String
  | .pass => none
  | .fault c => some c
  | .notJudged c => some c

def isNotJudged : OwnReading → Bool
  | .notJudged _ => true
  | _ => false

def HailInput.isGovOrUnderGov (h : HailInput) : Bool :=
  h.marker == some "GOVERNANCE" || strStartsWith h.path "events/governance/"

def HailInput.ref (h : HailInput) : String :=
  h.readableId.getD "" ++ " " ++ h.sha256

def HailInput.ref? (h : HailInput) : Option String :=
  h.readableId.map (fun id => id ++ " " ++ h.sha256)

def HailInput.signedWith (h : HailInput) (fullKey : String) (ns : String := "hail-governance") : Bool :=
  h.blocks.any (fun b => b.fullKey == fullKey && b.ns == ns)

def HailInput.proves (h : HailInput) (fullKey : String) : Bool :=
  h.signedWith fullKey "hail-governance"

-- ============================================================================
-- 4. Pass 0: Landing Order, `define.lands-once`, `define.ancestors`, `define.later-version`
-- ============================================================================

/-- Pure RFC 3629 UTF-8 byte encoding of a Unicode scalar (100% kernel-reducible). -/
def charUtf8Bytes (c : Char) : List UInt8 :=
  let n := c.toNat
  if n < 0x80 then
    [UInt8.ofNat n]
  else if n < 0x800 then
    [UInt8.ofNat (0xC0 + n / 64), UInt8.ofNat (0x80 + n % 64)]
  else if n < 0x10000 then
    [UInt8.ofNat (0xE0 + n / 4096), UInt8.ofNat (0x80 + (n / 64) % 64), UInt8.ofNat (0x80 + n % 64)]
  else
    [UInt8.ofNat (0xF0 + n / 262144), UInt8.ofNat (0x80 + (n / 4096) % 64),
     UInt8.ofNat (0x80 + (n / 64) % 64), UInt8.ofNat (0x80 + n % 64)]

/-- Pure kernel-reducible UTF-8 byte sequence of a `String`. -/
def utf8Bytes (s : String) : Kernel1.BytePath :=
  (s.toList.map charUtf8Bytes).flatten

/-- Projection of a committed file into `Kernel1.LandedFile` so `Oracle` executes
    `Kernel1`'s verified definitions directly. -/
def toLandedFile (commitIdx : Nat) (h : HailInput) : Kernel1.LandedFile :=
  { commitIdx := commitIdx
    path := utf8Bytes h.path
    hash := h.sha256
    readableId := h.readableId
    afterRefs := h.after.filterMap parseHailRef
    isGovOrUnderGov := h.isGovOrUnderGov
    ownReading := h.verdict }

/-- Flatten all files across commits with their commit indices. -/
def flattenCommits (commits : List CommitInput) : List (Nat × HailInput) :=
  go 0 commits
where
  go : Nat → List CommitInput → List (Nat × HailInput)
    | _, [] => []
    | n, c :: cs => c.adds.map (fun h => (n, h)) ++ go (n + 1) cs

/-- All `Kernel1.LandedFile`s across the entire record. -/
def allKernelFiles (commits : List CommitInput) : List Kernel1.LandedFile :=
  (flattenCommits commits).map (fun (n, h) => toLandedFile n h)

/-- `define.lands-once`: directly executes `Kernel1.isIdHolderBool`. -/
def computeSpent (allFiles : List Kernel1.LandedFile) (commitIdx : Nat) (h : HailInput) : Bool :=
  match h.readableId with
  | none => false
  | some _ => !(Kernel1.isIdHolderBool allFiles (toLandedFile commitIdx h))

structure LandedHail where
  atIdx : Nat
  commitIdx : Nat
  spent : Bool
  input : HailInput
  deriving Repr

/-- Sort files within one commit by UTF-8 byte order (`Kernel1.bytePathLt`). -/
def sortByBytePath (xs : List (HailInput × Bool)) : List (HailInput × Bool) :=
  sortBy (fun a b => Kernel1.bytePathLt (utf8Bytes a.1.path) (utf8Bytes b.1.path)) xs

/-- Remove the first element satisfying `p`, returning `(picked, rest)`. -/
def extractFirst {α : Type} (p : α → Bool) : List α → Option (α × List α)
  | [] => none
  | x :: xs =>
    if p x then some (x, xs)
    else
      match extractFirst p xs with
      | some (y, rest) => some (y, x :: rest)
      | none => none

/-- `define.landing` within a single commit: `after` dependencies first (broken by
    UTF-8 byte path order), then spent duplicate files in UTF-8 byte path order. -/
def orderCommit (allFiles : List Kernel1.LandedFile) (commitIdx : Nat) (adds : List HailInput) :
    List (HailInput × Bool) :=
  let tagged := sortByBytePath (adds.map (fun h => (h, computeSpent allFiles commitIdx h)))
  let nonSpent := tagged.filter (fun p => !p.2)
  let spentFiles := tagged.filter (fun p => p.2)
  loop nonSpent.length nonSpent [] ++ spentFiles
where
  loop : Nat → List (HailInput × Bool) → List (HailInput × Bool) → List (HailInput × Bool)
    | 0, _, acc => acc.reverse
    | fuel + 1, left, acc =>
      match left with
      | [] => acc.reverse
      | x :: xs =>
        let refs := left.filterMap (fun p => p.1.ref?)
        let ready := fun (p : HailInput × Bool) =>
          !(p.1.after.any (fun a => refs.contains a && p.1.ref? != some a))
        match extractFirst ready left with
        | some (picked, rest) => loop fuel rest (picked :: acc)
        | none => loop fuel xs (x :: acc)

/-- Land all commits into the global landing array with sequential `atIdx` indices. -/
def landRecord (commits : List CommitInput) : Array LandedHail :=
  let allFiles := allKernelFiles commits
  let ordered := goCommits allFiles 0 commits
  let indexed := indexFrom 0 ordered
  indexed.toArray
where
  goCommits (allFiles : List Kernel1.LandedFile) : Nat → List CommitInput → List (Nat × HailInput × Bool)
    | _, [] => []
    | n, c :: cs =>
      (orderCommit allFiles n c.adds).map (fun (h, sp) => (n, h, sp)) ++ goCommits allFiles (n + 1) cs
  indexFrom : Nat → List (Nat × HailInput × Bool) → List LandedHail
    | _, [] => []
    | idx, (cIdx, h, sp) :: rest =>
      { atIdx := idx, commitIdx := cIdx, spent := sp, input := h } :: indexFrom (idx + 1) rest

/-- Build `place : ref ↦ atIdx` for all non-spent files with a readable id. -/
def buildPlace (landed : Array LandedHail) : List (String × Nat) :=
  landed.toList.filterMap fun lh =>
    if lh.spent then none
    else lh.input.ref?.map (fun r => (r, lh.atIdx))

/-- Direct parent indices of `lh` (`define.ancestors`): refs in `after` that landed strictly before `lh`. -/
def parentIndices (place : List (String × Nat)) (lh : LandedHail) : List Nat :=
  lh.input.after.filterMap fun a =>
    match lookupAssoc place a with
    | some idx => if idx < lh.atIdx then some idx else none
    | none => none

/-- Exact `define.ancestors` via single descending sweep (every parent has `idx < cur`,
    so descending sweep is provably exact and O(n·deg) with zero cycles). -/
def ancestorsOf (landed : Array LandedHail) (place : List (String × Nat)) (lh : LandedHail) : List String :=
  let n := lh.atIdx
  let mark0 : Array Bool := Array.replicate n false
  let mark1 := (parentIndices place lh).foldl (fun arr idx => arr.set! idx true) mark0
  let markFinal := sweep n mark1
  collect markFinal.size 0 markFinal []
where
  sweep : Nat → Array Bool → Array Bool
    | 0, mark => mark
    | i + 1, mark =>
      let mark' :=
        if mark.getD i false then
          match landed[i]? with
          | some node => (parentIndices place node).foldl (fun arr pIdx => arr.set! pIdx true) mark
          | none => mark
        else mark
      sweep i mark'
  collect : Nat → Nat → Array Bool → List String → List String
    | 0, _, _, acc => acc
    | fuel + 1, i, mark, acc =>
      if h : i < mark.size then
        let acc' :=
          if mark[i] then
            match landed[i]? with
            | some node => node.input.ref :: acc
            | none => acc
          else acc
        collect fuel (i + 1) mark acc'
      else acc

/-- `define.later-version`: first index `x ∈ [1, n)` that is a non-spent `not-judged`
    `GOVERNANCE` hail or file under `events/governance/`, else `n`. -/
def findStopIdx (landed : Array LandedHail) : Nat :=
  go landed.size 1
where
  go : Nat → Nat → Nat
    | 0, _ => landed.size
    | fuel + 1, x =>
      if h : x < landed.size then
        let lh := landed[x]
        if !lh.spent && isNotJudged lh.input.verdict && lh.input.isGovOrUnderGov then x
        else go fuel (x + 1)
      else landed.size

-- ============================================================================
-- 5. Governing Body Predicates (`define.has-cover`, `define.active-keys`, etc.)
-- ============================================================================

def GovBody.findPerson (doc : GovBody) (name : String) : Option PersonEntry :=
  doc.people.find? (fun p => p.name == name)

def GovBody.findBot (doc : GovBody) (addr : String) : Option BotEntry :=
  doc.bots.find? (fun b => b.addr == addr)

def GovBody.findTeam (doc : GovBody) (name : String) : Option TeamEntry :=
  doc.teams.find? (fun t => t.name == name)

def isOwner (doc : GovBody) (who : String) : Bool :=
  if isPersonAddr who then
    match doc.findPerson (personNameOf who) with
    | some p => p.role == some "owner"
    | none => false
  else false

def isHost (doc : GovBody) (who : String) : Bool :=
  if isPersonAddr who then
    match doc.findPerson (personNameOf who) with
    | some p => p.standing == some "host"
    | none => false
  else false

def isOwnerOrHost (doc : GovBody) (who : String) : Bool :=
  isOwner doc who || isHost doc who

/-- `define.has-cover`: whether `who` has cover in governing body `doc`. -/
def hasCover (doc : GovBody) (who : String) : Bool :=
  if !doc.hasRootKeys then false
  else if isPersonAddr who then
    match doc.findPerson (personNameOf who) with
    | some p => p.firstKey.isSome || doc.rootHolder == some who
    | none => false
  else
    match doc.findBot who with
    | some b =>
      b.signingKey.isSome ||
      (match doc.findTeam (teamPrefixOf who) with
       | some t => !t.filers.isEmpty
       | none => false)
    | none => false

/-- All people (`person.<name>`) and bots listed in `doc`. -/
def allListedSenders (doc : GovBody) : List String :=
  doc.people.map (fun p => "person." ++ p.name) ++ doc.bots.map (fun b => b.addr)

/-- Every person and bot that has cover in `doc`. -/
def coveredIn (doc : GovBody) : List String :=
  (allListedSenders doc).filter (hasCover doc)

/-- Whether `keyId` appears in `retiredKeys` or `revokedKeys` (optionally matching `holder`). -/
def listedInRetired (xs : List RetiredKeyEntry) (k : KeyId) (holder : Option String := none) : Bool :=
  xs.any fun e => e.keyId == k && (match holder with | none => true | some h => e.holder == some h)

def listedInRevoked (xs : List RevokedKeyEntry) (k : KeyId) (holder : Option String := none) : Bool :=
  xs.any fun e => e.keyId == k && (match holder with | none => true | some h => e.holder == some h)

def listedInEnded (doc : GovBody) (k : KeyId) (holder : Option String := none) : Bool :=
  listedInRetired doc.retiredKeys k holder || listedInRevoked doc.revokedKeys k holder

/-- All keyIds taken by governing body `doc` (`define.active-keys` shadowing check). -/
def takenKeyIds (doc : GovBody) : List KeyId :=
  doc.rootKeys.map (·.keyId) ++
  doc.retiredKeys.map (·.keyId) ++
  doc.revokedKeys.map (·.keyId) ++
  doc.people.filterMap (fun p => p.firstKey.map (·.key.keyId)) ++
  doc.bots.filterMap (fun b => b.signingKey.map (·.key.keyId))

/-- Active key entry: `(keyId, (namespaces, keyVal))`. -/
abbrev ActiveKeyMap := List (KeyId × (List Namespace × KeyVal))

/-- `define.active-keys`: active keys of `holder` under governing state `st` and optional
    standing `SELF-GOVERNANCE` body `own`. -/
def activeKeys (holder : String) (st : GovBody) (own : Option SelfBody) : ActiveKeyMap :=
  if !st.hasRootKeys then []
  else if isPersonAddr holder then
    match st.findPerson (personNameOf holder) with
    | none => []
    | some p =>
      let taken := takenKeyIds st
      let m0 : ActiveKeyMap :=
        match own with
        | none => []
        | some sb =>
          sb.keys.foldl (fun acc kw =>
            if taken.contains kw.key.keyId then acc
            else upsertStr acc kw.key.keyId (kw.namespaces, kw.key)) []
      let m1 : ActiveKeyMap :=
        match p.firstKey with
        | none => m0
        | some fk => upsertStr m0 fk.key.keyId (fk.namespaces, fk.key)
      if st.rootHolder == some holder then
        st.rootKeys.foldl (fun acc rk => upsertStr acc rk.keyId (allNamespaces, rk)) m1
      else m1
  else
    match st.findBot holder with
    | none => []
    | some b =>
      match b.signingKey with
      | none => []
      | some sk => [(sk.key.keyId, (sk.namespaces, sk.key))]

-- ============================================================================
-- 6. Pass 1: Governing Chain (`pass.governance`, `rule.governance`)
-- ============================================================================

def sameFullKeySet (a b : List String) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

def pinRootsOk (pin : Option PinInput) (firstRoots : List KeyVal) : Bool :=
  match pin with
  | none => true
  | some p =>
    match p.rootKeys with
    | none => true
    | some prks => sameFullKeySet prks (firstRoots.map (·.fullKey))

def fNamesHead (g : HailInput) (head : LandedHail) : Bool :=
  g.supersedes == [head.input.ref]

def fRecordFixed (gDoc headDoc : GovBody) : Bool :=
  gDoc.kind == headDoc.kind &&
  (gDoc.signing == .enforced || headDoc.signing != .enforced) &&
  (gDoc.hasRootKeys || !headDoc.hasRootKeys)

def fMayGovern (g : HailInput) (headDoc : GovBody) : Bool :=
  if headDoc.hasRootKeys then g.sender == headDoc.rootHolder.getD ""
  else isOwnerOrHost headDoc g.sender

def fRootSigned (g : HailInput) (gDoc headDoc : GovBody) : Bool :=
  if headDoc.hasRootKeys then
    headDoc.rootKeys.any (fun rk => g.signedWith rk.fullKey "hail-governance")
  else if gDoc.hasRootKeys then
    g.sender == gDoc.rootHolder.getD "" &&
    gDoc.rootKeys.any (fun rk => g.signedWith rk.fullKey "hail-governance")
  else true

/-- Facts of `rule.governance` before `no-tie`. -/
def govBeforeTie (g : HailInput) (gDoc : GovBody) (head : LandedHail) (headDoc : GovBody) : Bool :=
  fNamesHead g head &&
  fRecordFixed gDoc headDoc &&
  fMayGovern g headDoc &&
  fRootSigned g gDoc headDoc

def fRootKeysProven (g : HailInput) (gDoc headDoc : GovBody) : Bool :=
  let headFulls := headDoc.rootKeys.map (·.fullKey)
  gDoc.rootKeys.all fun rk => headFulls.contains rk.fullKey || g.proves rk.fullKey

def jsonTableKept (headTbl nextTbl : List (String × Json)) : Bool :=
  headTbl.all fun (n, e) =>
    match lookupAssoc nextTbl n with
    | some e' => canonEq e e'
    | none => false

def fTablesKept (gDoc headDoc : GovBody) : Bool :=
  jsonTableKept headDoc.retiredPeople gDoc.retiredPeople &&
  jsonTableKept headDoc.retiredIdentities gDoc.retiredIdentities &&
  jsonTableKept (headDoc.retiredKeys.map (fun e => (e.name, e.raw)))
                (gDoc.retiredKeys.map (fun e => (e.name, e.raw))) &&
  jsonTableKept (headDoc.revokedKeys.map (fun e => (e.name, e.raw)))
                (gDoc.revokedKeys.map (fun e => (e.name, e.raw)))

def fRevokedOnce (gDoc headDoc : GovBody) : Bool :=
  let hadNames := headDoc.revokedKeys.map (·.name)
  let hadIds := headDoc.revokedKeys.map (·.keyId)
  gDoc.revokedKeys.all fun e =>
    hadNames.contains e.name || !hadIds.contains e.keyId

def fLeavesListed (gDoc headDoc : GovBody) : Bool :=
  let nextRoots := gDoc.rootKeys.map (·.keyId)
  let rootsOk :=
    headDoc.rootKeys.all fun rk =>
      nextRoots.contains rk.keyId || listedInRetired gDoc.retiredKeys rk.keyId headDoc.rootHolder
  let peopleOk :=
    headDoc.people.all fun p =>
      let nowOpt := gDoc.findPerson p.name
      let personKept := nowOpt.isSome || (lookupAssoc gDoc.retiredPeople p.name).isSome
      let firstKeyKept :=
        match p.firstKey with
        | none => true
        | some fk =>
          let stillSame :=
            match nowOpt with
            | some np =>
              match np.firstKey with
              | some nfk => nfk.key.keyId == fk.key.keyId
              | none => false
            | none => false
          stillSame || listedInEnded gDoc fk.key.keyId (some ("person." ++ p.name))
      personKept && firstKeyKept
  let botsOk :=
    headDoc.bots.all fun b =>
      match b.signingKey with
      | none => true
      | some sk =>
        let stillSame :=
          match gDoc.findBot b.addr with
          | some nb =>
            match nb.signingKey with
            | some nsk => nsk.key.keyId == sk.key.keyId
            | none => false
          | none => false
        stillSame || listedInEnded gDoc sk.key.keyId (some b.addr)
  rootsOk && peopleOk && botsOk

def fCoverKept (gDoc : GovBody) (hadCover : List String) : Bool :=
  if gDoc.signing == .enforced then true
  else
    (allListedSenders gDoc).all fun who =>
      !hadCover.contains who || hasCover gDoc who

def fRootNotRevoked (gDoc : GovBody) (rootHistory : List KeyId) : Bool :=
  let allRoots := rootHistory ++ gDoc.rootKeys.map (·.keyId)
  gDoc.revokedKeys.all fun rv => !allRoots.contains rv.keyId

def fCutInAncestors (gDoc headDoc : GovBody) (anc : List String) : Bool :=
  let hadNames := headDoc.revokedKeys.map (·.name)
  gDoc.revokedKeys.all fun e =>
    hadNames.contains e.name || e.cuts.all (fun cut => anc.contains cut)

/-- Find the first rival `GOVERNANCE` hail in the same commit (`define.no-tie`). -/
def findGovRival (landed : Array LandedHail) (stopIdx : Nat)
    (judgedGov : List (Nat × (Bool × Nat)))
    (lh : LandedHail) (head : LandedHail) (headDoc : GovBody) : Option Nat :=
  go stopIdx 1
where
  go : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, y =>
      if y < stopIdx then
        if y == lh.atIdx then go fuel (y + 1)
        else
          match landed[y]? with
          | none => go fuel (y + 1)
          | some other =>
            if other.spent || other.commitIdx != lh.commitIdx ||
               other.input.marker != some "GOVERNANCE" || other.input.verdict != .pass then
              go fuel (y + 1)
            else
              let tied :=
                if y < lh.atIdx then
                  match lookupNat judgedGov y with
                  | some (ok, headAtY) => ok && headAtY == head.atIdx
                  | none => false
                else
                  match other.input.govBody with
                  | some oDoc => govBeforeTie other.input oDoc head headDoc
                  | none => false
              if tied then some y else go fuel (y + 1)
      else none

/-- Judge `rule.governance`: returns `none` if all 12 facts hold, else `some (code, fact, byIdx)`. -/
def judgeGovernance (landed : Array LandedHail) (place : List (String × Nat)) (stopIdx : Nat)
    (judgedGov : List (Nat × (Bool × Nat)))
    (lh : LandedHail) (gDoc : GovBody) (head : LandedHail) (headDoc : GovBody)
    (rootHistory : List KeyId) (hadCover : List String) :
    Option (String × String × Option Nat) :=
  if !fNamesHead lh.input head then some ("h-gov-chain-fork", "names-head", none)
  else if !fRecordFixed gDoc headDoc then some ("h-record-fixed", "record-fixed", none)
  else if !fMayGovern lh.input headDoc then some ("h-gov-sender", "may-govern", none)
  else if !fRootSigned lh.input gDoc headDoc then some ("h-signature-required", "root-signed", none)
  else
    match findGovRival landed stopIdx judgedGov lh head headDoc with
    | some rivalIdx => some ("h-gov-chain-fork", "no-tie", some rivalIdx)
    | none =>
      if !fRootKeysProven lh.input gDoc headDoc then some ("h-pop-missing", "root-keys-proven", none)
      else if !fTablesKept gDoc headDoc then some ("h-gov-monotone-dropped", "tables-kept", none)
      else if !fRevokedOnce gDoc headDoc then some ("h-key-revoked-again", "revoked-once", none)
      else if !fLeavesListed gDoc headDoc then some ("h-gov-not-retired", "leaves-listed", none)
      else if !fCoverKept gDoc hadCover then some ("h-gov-cover-dropped", "cover-kept", none)
      else if !fRootNotRevoked gDoc rootHistory then some ("h-root-protected", "root-not-revoked", none)
      else if !fCutInAncestors gDoc headDoc (ancestorsOf landed place lh) then
        some ("h-cut-not-ancestor", "cut-in-ancestors", none)
      else none

/-- State threaded through `pass.governance`. -/
structure GovPassState where
  head : LandedHail
  headDoc : GovBody
  /-- Standing governing hails stored oldest-first (head is last). -/
  standing : List (LandedHail × GovBody)
  rootHistory : List KeyId
  hadCover : List String
  before : List (Nat × (LandedHail × GovBody))
  judgedGov : List (Nat × (Bool × Nat))
  results : List (Nat × (String × Option String × Option String × Option Nat))
  halted : Option (String × String)
  deriving Repr

def stepGovPass (landed : Array LandedHail) (place : List (String × Nat))
    (stopIdx : Nat) (pin : Option PinInput)
    (st : GovPassState) (x : Nat) : GovPassState :=
  if st.halted.isSome then st
  else
    match landed[x]? with
    | none => st
    | some g =>
      let st1 := { st with before := upsertNat st.before x (st.head, st.headDoc) }
      if g.input.marker != some "GOVERNANCE" || (lookupNat st1.results x).isSome then st1
      else if g.input.verdict != .pass then
        { st1 with results := upsertNat st1.results x ("void", ownReadingCode g.input.verdict, some "own-reading", none) }
      else
        match g.input.govBody with
        | none =>
          { st1 with results := upsertNat st1.results x ("void", ownReadingCode g.input.verdict, some "own-reading", none) }
        | some gDoc =>
          let pre := govBeforeTie g.input gDoc st1.head st1.headDoc
          let judged' := upsertNat st1.judgedGov x (pre, st1.head.atIdx)
          match judgeGovernance landed place stopIdx judged' g gDoc st1.head st1.headDoc st1.rootHistory st1.hadCover with
          | some (code, fact, byIdx) =>
            { st1 with
              judgedGov := judged'
              results := upsertNat st1.results x ("void", some code, some fact, byIdx) }
          | none =>
            let wasNamed := st1.headDoc.hasRootKeys
            if !wasNamed && gDoc.hasRootKeys && !pinRootsOk pin gDoc.rootKeys then
              { st1 with
                judgedGov := judged'
                halted := some ("h-record-pin", "pin") }
            else
              { st1 with
                head := g
                headDoc := gDoc
                standing := st1.standing ++ [(g, gDoc)]
                rootHistory := st1.rootHistory ++ gDoc.rootKeys.map (·.keyId)
                hadCover := st1.hadCover ++ coveredIn gDoc
                judgedGov := judged'
                results := upsertNat st1.results x ("stands", none, none, none) }

def runGovLoop (landed : Array LandedHail) (place : List (String × Nat))
    (stopIdx : Nat) (pin : Option PinInput) (init : GovPassState) : GovPassState :=
  go (stopIdx - 1) 1 init
where
  go : Nat → Nat → GovPassState → GovPassState
    | 0, _, st => st
    | fuel + 1, x, st =>
      if x < stopIdx then
        go fuel (x + 1) (stepGovPass landed place stopIdx pin st x)
      else st

-- ============================================================================
-- 7. Revocations & Falls (`define.revocation`, `define.falls`)
-- ============================================================================

/-- Map `keyId ↦ (keptRefs, revokingGovIdx)` computed from standing governing hails
    landing strictly before `limit`. -/
abbrev RevokedMap := List (KeyId × (List String × Nat))

def computeRevoked (landed : Array LandedHail) (place : List (String × Nat))
    (standing : List (LandedHail × GovBody)) (limit : Nat) : RevokedMap :=
  (standing.foldl step ([], [])).1
where
  step (acc : RevokedMap × List String) (entry : LandedHail × GovBody) : RevokedMap × List String :=
    let (out, had) := acc
    let (r, rDoc) := entry
    if r.atIdx >= limit then (out, had)
    else
      let fresh : RevokedMap :=
        rDoc.revokedKeys.foldl (fun fr e =>
          if had.contains e.name || (lookupAssoc out e.keyId).isSome then fr
          else
            let cutAnc := e.cuts.foldl (fun ks cut =>
              let extra :=
                match lookupAssoc place cut with
                | some cIdx =>
                  if cIdx < r.atIdx then
                    match landed[cIdx]? with
                    | some node => ancestorsOf landed place node
                    | none => []
                  else []
                | none => []
              ks ++ extra) e.cuts
            match lookupAssoc fr e.keyId with
            | some (prevKeep, _) => upsertStr fr e.keyId (prevKeep ++ cutAnc, r.atIdx)
            | none => upsertStr fr e.keyId (cutAnc, r.atIdx)) []
      let out' := fresh.foldl (fun m (k, v) => upsertStr m k v) out
      (out', rDoc.revokedKeys.map (·.name))

def isKeyRevokedForRef (rev : RevokedMap) (k : KeyId) (ref : String) : Bool :=
  match lookupAssoc rev k with
  | some (keep, _) => !keep.contains ref
  | none => false

/-- Standing `SELF-GOVERNANCE` record kept during `pass.self`. -/
structure StoodSelf where
  lh : LandedHail
  body : SelfBody
  /-- `some ks` when governing state named root keys; `none` otherwise. -/
  signedBy : Option (List KeyId)
  /-- `atIdx` of the standing own hail it superseded, if any. -/
  namedPrev : Option Nat
  deriving Repr

/-- Map `selfAtIdx ↦ (code, byAtIdx)` for fallen `SELF-GOVERNANCE` hails before `limit`. -/
abbrev FallenMap := List (Nat × (String × Nat))

/-- Fixed-point propagation of `h-gov-chain-fork` over `stood`. -/
def propagateForks (stood : List StoodSelf) (fallen : FallenMap) : FallenMap :=
  go stood.length fallen
where
  oneSweep (f : FallenMap) : FallenMap :=
    stood.foldl (fun acc s =>
      if (lookupNat acc s.lh.atIdx).isSome then acc
      else
        match s.namedPrev with
        | some prevIdx =>
          if (lookupNat acc prevIdx).isSome then
            upsertNat acc s.lh.atIdx ("h-gov-chain-fork", prevIdx)
          else acc
        | none => acc) f
  go : Nat → FallenMap → FallenMap
    | 0, f => f
    | fuel + 1, f => go fuel (oneSweep f)

/-- `define.falls`: all `SELF-GOVERNANCE` hails in `stood` that have fallen by what landed before `limit`. -/
def computeFalls (landed : Array LandedHail) (place : List (String × Nat))
    (standing : List (LandedHail × GovBody)) (stood : List StoodSelf) (limit : Nat) : FallenMap :=
  standing.foldl (fun fallen (r, _) =>
    if r.atIdx >= limit then fallen
    else
      let rev := computeRevoked landed place standing (r.atIdx + 1)
      let fallen1 :=
        stood.foldl (fun acc s =>
          if (lookupNat acc s.lh.atIdx).isSome || !(s.lh.atIdx < r.atIdx) then acc
          else
            match s.signedBy with
            | some ks =>
              if !ks.isEmpty && ks.all (fun k => isKeyRevokedForRef rev k s.lh.input.ref) then
                upsertNat acc s.lh.atIdx ("h-key-revoked", r.atIdx)
              else acc
            | none => acc) fallen
      propagateForks stood fallen1) []

/-- `define.governing-state`: the standing `SELF-GOVERNANCE` hail of `sender` at `limit`. -/
def ownAt (landed : Array LandedHail) (place : List (String × Nat))
    (standing : List (LandedHail × GovBody)) (stood : List StoodSelf)
    (sender : String) (limit : Nat) : Option StoodSelf :=
  let fallen := computeFalls landed place standing stood limit
  stood.foldl (fun cur s =>
    if s.lh.input.sender == sender && s.lh.atIdx < limit && (lookupNat fallen s.lh.atIdx).isNone then
      some s
    else cur) none

-- ============================================================================
-- 8. Pass 2: Person's Own Chain (`pass.self`, `rule.self`)
-- ============================================================================

def selfSigners (s : HailInput) (st : GovBody) (cur : Option StoodSelf) : List (KeyId × List Namespace) :=
  (activeKeys s.sender st (cur.map (·.body))).filterMap fun (k, (ns, kv)) =>
    if s.signedWith kv.fullKey "hail-governance" then some (k, ns) else none

def selfNewKeys (sb : SelfBody) (cur : Option StoodSelf) : List KeyVal :=
  let hadIds : List KeyId := match cur with | none => [] | some c => c.body.keys.map (fun kw => kw.key.keyId)
  (sb.keys.map (fun kw => kw.key)).filter fun kv => !hadIds.contains kv.keyId

def fSelfPerson (s : HailInput) (st : GovBody) : Bool :=
  isPersonAddr s.sender && (st.findPerson (personNameOf s.sender)).isSome

def fSelfNamesOwn (landed : Array LandedHail) (place : List (String × Nat))
    (lh : LandedHail) (cur : Option StoodSelf) : Bool :=
  match cur with
  | none => lh.input.supersedes.isEmpty
  | some c =>
    lh.input.supersedes == [c.lh.input.ref] &&
    (ancestorsOf landed place lh).contains c.lh.input.ref

def fSelfKeysWithRootKeys (sb : SelfBody) (st : GovBody) : Bool :=
  st.hasRootKeys || (!sb.hasKeysTable && !sb.hasRetiredKeysTable)

def fSelfSigned (s : HailInput) (st : GovBody) (cur : Option StoodSelf) : Bool :=
  !st.hasRootKeys || !(selfSigners s st cur).isEmpty

def fSelfKeyGoverns (s : HailInput) (st : GovBody) (cur : Option StoodSelf) : Bool :=
  !st.hasRootKeys || (selfSigners s st cur).any (fun (_, ns) => ns.contains .hailGovernance)

/-- Facts of `rule.self` before `self-no-tie`. -/
def selfBeforeTie (landed : Array LandedHail) (place : List (String × Nat))
    (lh : LandedHail) (sb : SelfBody) (st : GovBody) (cur : Option StoodSelf) : Bool :=
  fSelfPerson lh.input st &&
  fSelfNamesOwn landed place lh cur &&
  fSelfKeysWithRootKeys sb st &&
  fSelfSigned lh.input st cur &&
  fSelfKeyGoverns lh.input st cur

def fSelfIntervalsOwn (s : HailInput) (sb : SelfBody) (st : GovBody) : Bool :=
  sb.intervals.all fun bAddr =>
    match st.findBot bAddr with
    | some b => b.answeredBy == s.sender
    | none => false

def fSelfTablesKept (sb : SelfBody) (cur : Option StoodSelf) : Bool :=
  match cur with
  | none => true
  | some c =>
    jsonTableKept (c.body.retiredKeys.map (fun e => (e.name, e.raw)))
                  (sb.retiredKeys.map (fun e => (e.name, e.raw)))

def fSelfRetiresOwn (sb : SelfBody) (cur : Option StoodSelf) : Bool :=
  let hadNames : List String := match cur with | none => [] | some c => c.body.retiredKeys.map (fun e => e.name)
  let gaveIds : List KeyId := match cur with | none => [] | some c => c.body.keys.map (fun kw => kw.key.keyId)
  sb.retiredKeys.all fun e => hadNames.contains e.name || gaveIds.contains e.keyId

def fSelfKeysNotEnded (sb : SelfBody) (st : GovBody) (cur : Option StoodSelf) : Bool :=
  let endedIds := st.retiredKeys.map (fun e => e.keyId) ++ st.revokedKeys.map (fun e => e.keyId)
  (selfNewKeys sb cur).all fun kv => !endedIds.contains kv.keyId

def fSelfKeysNew (sb : SelfBody) (cur : Option StoodSelf) (givenKeys : List KeyId) : Bool :=
  (selfNewKeys sb cur).all fun kv => !givenKeys.contains kv.keyId

def fSelfKeysProven (s : HailInput) (sb : SelfBody) (cur : Option StoodSelf) : Bool :=
  let hadFulls : List String := match cur with | none => [] | some c => c.body.keys.map (fun kw => kw.key.fullKey)
  sb.keys.all fun kw => hadFulls.contains kw.key.fullKey || s.proves kw.key.fullKey

def fSelfLeavesListed (sb : SelfBody) (cur : Option StoodSelf) : Bool :=
  match cur with
  | none => true
  | some c =>
    let givesIds := sb.keys.map (·.key.keyId)
    c.body.keys.all fun kw =>
      givesIds.contains kw.key.keyId || listedInRetired sb.retiredKeys kw.key.keyId none

/-- Find the first rival `SELF-GOVERNANCE` hail of the same sender in the same commit (`define.self-no-tie`). -/
def findSelfRival (landed : Array LandedHail) (place : List (String × Nat)) (stopIdx : Nat)
    (standing : List (LandedHail × GovBody)) (before : List (Nat × (LandedHail × GovBody)))
    (stood : List StoodSelf) (judgedSelf : List (Nat × (Bool × Option Nat)))
    (lh : LandedHail) (cur : Option StoodSelf) : Option Nat :=
  go stopIdx 1
where
  go : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, y =>
      if y < stopIdx then
        if y == lh.atIdx then go fuel (y + 1)
        else
          match landed[y]? with
          | none => go fuel (y + 1)
          | some other =>
            if other.spent || other.commitIdx != lh.commitIdx ||
               other.input.marker != some "SELF-GOVERNANCE" || other.input.verdict != .pass ||
               other.input.sender != lh.input.sender then
              go fuel (y + 1)
            else
              let tied : Bool :=
                if y < lh.atIdx then
                  match lookupNat judgedSelf y with
                  | some (ok, baseAtY) => ok && baseAtY == cur.map (fun s => s.lh.atIdx)
                  | none => false
                else
                  match other.input.selfBody, lookupNat before y with
                  | some oSb, some (_, oSt) =>
                    let there := ownAt landed place standing stood other.input.sender y
                    selfBeforeTie landed place other oSb oSt there &&
                    there.map (fun s => s.lh.atIdx) == cur.map (fun s => s.lh.atIdx)
                  | _, _ => false
              if tied then some y else go fuel (y + 1)
      else none

/-- Judge `rule.self`: returns `none` if all 13 facts hold, else `some (code, fact, byIdx)`. -/
def judgeSelf (landed : Array LandedHail) (place : List (String × Nat)) (stopIdx : Nat)
    (standing : List (LandedHail × GovBody)) (before : List (Nat × (LandedHail × GovBody)))
    (stood : List StoodSelf) (judgedSelf : List (Nat × (Bool × Option Nat)))
    (lh : LandedHail) (sb : SelfBody) (st : GovBody) (cur : Option StoodSelf)
    (givenKeys : List KeyId) : Option (String × String × Option Nat) :=
  if !fSelfPerson lh.input st then some ("h-address-listed", "self-person", none)
  else if !fSelfNamesOwn landed place lh cur then some ("h-gov-chain-fork", "self-names-own", none)
  else if !fSelfKeysWithRootKeys sb st then some ("h-gov-key", "self-keys-with-root-keys", none)
  else if !fSelfSigned lh.input st cur then some ("h-signature-required", "self-signed", none)
  else if !fSelfKeyGoverns lh.input st cur then some ("h-key-namespace", "self-key-governs", none)
  else
    match findSelfRival landed place stopIdx standing before stood judgedSelf lh cur with
    | some rivalIdx => some ("h-gov-chain-fork", "self-no-tie", some rivalIdx)
    | none =>
      if !fSelfIntervalsOwn lh.input sb st then some ("h-interval-scope", "self-intervals-own", none)
      else if !fSelfTablesKept sb cur then some ("h-gov-monotone-dropped", "self-tables-kept", none)
      else if !fSelfRetiresOwn sb cur then some ("h-key-not-own", "self-retires-own", none)
      else if !fSelfKeysNotEnded sb st cur then some ("h-identity-retired-live", "self-keys-not-ended", none)
      else if !fSelfKeysNew sb cur givenKeys then some ("h-identity-duplicate", "self-keys-new", none)
      else if !fSelfKeysProven lh.input sb cur then some ("h-pop-missing", "self-keys-proven", none)
      else if !fSelfLeavesListed sb cur then some ("h-gov-not-retired", "self-leaves-listed", none)
      else none

def govGivenKeys (doc : GovBody) : List KeyId :=
  doc.rootKeys.map (fun rk => rk.keyId) ++
  doc.people.filterMap (fun p => p.firstKey.map (fun fk => fk.key.keyId)) ++
  doc.bots.filterMap (fun b => b.signingKey.map (fun sk => sk.key.keyId))

structure SelfPassState where
  stood : List StoodSelf
  givenKeys : List KeyId
  noted : Nat
  judgedSelf : List (Nat × (Bool × Option Nat))
  results : List (Nat × (String × Option String × Option String × Option Nat))
  deriving Repr

def advanceNoted (standing : Array (LandedHail × GovBody)) (x : Nat) (noted : Nat) (givenKeys : List KeyId) :
    Nat × List KeyId :=
  go (standing.size - noted) noted givenKeys
where
  go : Nat → Nat → List KeyId → Nat × List KeyId
    | 0, idx, acc => (idx, acc)
    | fuel + 1, idx, acc =>
      if h : idx < standing.size then
        let (r, rDoc) := standing[idx]
        if r.atIdx < x then go fuel (idx + 1) (acc ++ govGivenKeys rDoc)
        else (idx, acc)
      else (idx, acc)

def runSelfPass (landed : Array LandedHail) (place : List (String × Nat)) (stopIdx : Nat)
    (standing : List (LandedHail × GovBody)) (before : List (Nat × (LandedHail × GovBody)))
    (results0 : List (Nat × (String × Option String × Option String × Option Nat))) :
    SelfPassState :=
  let stArr := standing.toArray
  go (stopIdx - 1) 1 stArr { stood := [], givenKeys := [], noted := 0, judgedSelf := [], results := results0 }
where
  go : Nat → Nat → Array (LandedHail × GovBody) → SelfPassState → SelfPassState
    | 0, _, _, st => st
    | fuel + 1, x, stArr, st =>
      if x < stopIdx then
        let st' :=
          match landed[x]? with
          | none => st
          | some s =>
            if s.input.marker != some "SELF-GOVERNANCE" || (lookupNat st.results x).isSome then st
            else if s.input.verdict != .pass then
              let resTag := if isNotJudged s.input.verdict then "not-judged" else "void"
              { st with results := upsertNat st.results x (resTag, ownReadingCode s.input.verdict, some "own-reading", none) }
            else
              match s.input.selfBody, lookupNat before x with
              | some sb, some (_, govDoc) =>
                let (noted', given') := advanceNoted stArr x st.noted st.givenKeys
                let cur := ownAt landed place standing st.stood s.input.sender x
                let pre := selfBeforeTie landed place s sb govDoc cur
                let judged' := upsertNat st.judgedSelf x (pre, cur.map (fun s => s.lh.atIdx))
                match judgeSelf landed place stopIdx standing before st.stood judged' s sb govDoc cur given' with
                | some (code, fact, byIdx) =>
                  { st with
                    noted := noted'
                    givenKeys := given'
                    judgedSelf := judged'
                    results := upsertNat st.results x ("void", some code, some fact, byIdx) }
                | none =>
                  let sigs :=
                    if govDoc.hasRootKeys then
                      some ((selfSigners s.input govDoc cur).filter (fun p => p.2.contains .hailGovernance) |>.map Prod.fst)
                    else none
                  let entry : StoodSelf :=
                    { lh := s, body := sb, signedBy := sigs, namedPrev := cur.map (fun s => s.lh.atIdx) }
                  { st with
                    noted := noted'
                    givenKeys := given' ++ sb.keys.map (fun kw => kw.key.keyId)
                    stood := st.stood ++ [entry]
                    judgedSelf := judged'
                    results := upsertNat st.results x ("stands", none, none, none) }
              | _, _ => st
        go fuel (x + 1) stArr st'
      else st

-- ============================================================================
-- 9. Pass 3: Ordinary Hail Cover & Cover-Falls (`pass.hails`, `rule.cover`)
-- ============================================================================

def namespaceOfMarker (marker : Option String) : Namespace :=
  match marker with
  | some "DECISION" => .hailDecision
  | some "GOVERNANCE" | some "SELF-GOVERNANCE" | some "REDACTION" => .hailGovernance
  | _ => .hail

def isDirectOnly (marker : Option String) : Bool :=
  marker == some "VERDICT"

def isAlwaysCovered (marker : Option String) : Bool :=
  match marker with
  | some "AWAY" | some "BACK" | some "EXPIRE" | some "FORCED END" | some "STOP" => true
  | _ => false

def fSenderListed (h : HailInput) (st : GovBody) : Bool :=
  if isPersonAddr h.sender then (st.findPerson (personNameOf h.sender)).isSome
  else (st.findBot h.sender).isSome

def needsSig (h : HailInput) (st : GovBody) : Bool :=
  st.hasRootKeys &&
  (st.signing == .enforced || hasCover st h.sender ||
   namespaceOfMarker h.marker != .hail || isDirectOnly h.marker || isAlwaysCovered h.marker)

/-- `define.covered`, `define.vouched`: directly executes `Kernel2.vouchSelect` for bots without
    a signing key (so 0 or ≥ 2 matching listed filers both yield `(none, [])` fail-closed). -/
def coveringKeys (h : HailInput) (st : GovBody) (own : Option SelfBody) :
    Option String × ActiveKeyMap :=
  let nsStr := nsToStr (namespaceOfMarker h.marker)
  match st.findBot h.sender with
  | some b =>
    if b.signingKey.isNone then
      let filers := match st.findTeam (teamPrefixOf h.sender) with
        | some t => t.filers
        | none => []
      match Kernel2.vouchSelect filers (fun f =>
        (activeKeys f st none).filter fun (_, (_, kv)) => h.signedWith kv.fullKey nsStr) with
      | some (f, ks) => (some f, ks)
      | none => (none, [])
    else
      let act := activeKeys h.sender st none
      (some h.sender, act.filter fun (_, (_, kv)) => h.signedWith kv.fullKey nsStr)
  | none =>
    let act := activeKeys h.sender st own
    (some h.sender, act.filter fun (_, (_, kv)) => h.signedWith kv.fullKey nsStr)

def countingKeys (h : HailInput) (st : GovBody) (own : Option SelfBody) :
    Option String × List (KeyId × String) :=
  let (who, keys) := coveringKeys h st own
  let needNs := namespaceOfMarker h.marker
  let good := keys.filterMap fun (k, (ns, kv)) =>
    if ns.contains needNs then some (k, kv.text) else none
  (who, good)

/-- Judge `rule.cover`: returns `none` if all 4 facts hold, else `some (code, fact)`. -/
def judgeCover (h : HailInput) (st : GovBody) (own : Option SelfBody) :
    Option (String × String) :=
  if !fSenderListed h st then some ("h-address-listed", "sender-listed")
  else if !needsSig h st then none
  else
    let (who, cov) := coveringKeys h st own
    if cov.isEmpty then some ("h-signature-required", "covered")
    else
      let needNs := namespaceOfMarker h.marker
      if !(cov.any (fun (_, (ns, _)) => ns.contains needNs)) then
        some ("h-key-namespace", "key-takes-namespace")
      else if isDirectOnly h.marker && who != some h.sender then
        some ("h-verdict-independence", "signed-directly")
      else none

structure LandedPlain where
  atIdx : Nat
  ownAtLanding : Option StoodSelf
  signerWho : Option String
  counting : List (KeyId × String)
  deriving Repr

structure CoverInfo where
  kind : String
  signer : Option String
  keys : List String
  deriving DecidableEq, Repr

/-- Apply `define.cover-falls` to one standing ordinary hail. -/
def evalCoverFalls (landed : Array LandedHail) (place : List (String × Nat))
    (standing : List (LandedHail × GovBody)) (stood : List StoodSelf)
    (before : List (Nat × (LandedHail × GovBody)))
    (lp : LandedPlain) :
    Except (Nat × Option Nat) CoverInfo :=
  match lp.signerWho with
  | none => .ok { kind := "unsigned", signer := none, keys := [] }
  | some who =>
    match landed[lp.atIdx]?, lookupNat before lp.atIdx with
    | some lh, some (_, stDoc) =>
      let initGave : Option Nat := lp.ownAtLanding.map (·.lh.atIdx)
      let rec walk (rs : List (LandedHail × GovBody)) (left : List (KeyId × String)) (gave : Option Nat) :
          Except (Nat × Option Nat) CoverInfo :=
        match rs with
        | [] =>
          let covKind := if who == lh.input.sender then "signed" else "vouched"
          .ok { kind := covKind, signer := some who, keys := sortBy strLt (left.map Prod.snd) }
        | (r, _) :: rest =>
          if r.atIdx < lp.atIdx then walk rest left gave
          else
            let rev := computeRevoked landed place standing (r.atIdx + 1)
            let gone := computeFalls landed place standing stood (r.atIdx + 1)
            let last := stood.foldl (fun acc s =>
              if s.lh.input.sender == lh.input.sender && s.lh.atIdx < lp.atIdx &&
                 (lookupNat gone s.lh.atIdx).isNone then some s else acc) none
            let still := (countingKeys lh.input stDoc (last.map (·.body))).2
            let taken := left.filter (fun (k, _) => isKeyRevokedForRef rev k lh.input.ref)
            let left' := left.filter (fun (k, _) =>
              still.any (fun p => p.1 == k) && !taken.any (fun p => p.1 == k))
            if left'.isEmpty then
              let revByR := taken.any fun (k, _) =>
                match lookupAssoc rev k with
                | some (_, revAt) => revAt == r.atIdx
                | none => false
              let byAt := if revByR then some r.atIdx else gave
              .error (r.atIdx, byAt)
            else
              walk rest left' (last.map (·.lh.atIdx))
      walk standing lp.counting initGave
    | _, _ => .ok { kind := "unsigned", signer := none, keys := [] }

-- ============================================================================
-- 10. Pass 4: Matters (`pass.matters`, `rule.matter`, `define.grant-in-force`)
-- ============================================================================

structure MatterRec where
  ref : String
  id : String
  sha256 : String
  name : String
  title : String
  team : Option String
  parent : Option String
  serves : List String
  tags : List String
  status : String
  closed : Bool
  deriving DecidableEq, Repr

def localMatterRef (recordId value : String) : Option String :=
  match splitFirstSlash value with
  | none => some value
  | some (first, rest) => if first == recordId then some rest else none

def matterTeamOf (h : HailInput) (st : GovBody) : Option String :=
  if st.kind != .org then none
  else
    match h.matterTeam with
    | some t => some t
    | none => if isPersonAddr h.sender then none else some (teamPrefixOf h.sender)

def hasAnyMatterKey (h : HailInput) : Bool :=
  h.matterName.isSome || h.matterTitle.isSome || h.matterTeam.isSome ||
  h.matterParent.isSome || !h.matterServes.isEmpty || !h.matterTags.isEmpty ||
  h.matterStatus.isSome

def lookupMatter (ms : List MatterRec) (ref : String) : Option MatterRec :=
  ms.find? (fun m => m.ref == ref)

def updateMatterInList (ms : List MatterRec) (ref : String) (f : MatterRec → MatterRec) : List MatterRec :=
  ms.map fun m => if m.ref == ref then f m else m

def saidMatterParent (h : HailInput) : Option String :=
  match h.matterParent with
  | some "none" => none
  | other => other

/-- `define.matter-does`: apply a counting hail's matter changes. -/
def applyMatterDoes (ms : List MatterRec) (lh : LandedHail) (st : GovBody) (recordId : String) :
    List MatterRec :=
  let h := lh.input
  match h.matter with
  | none =>
    if h.matterName.isSome then
      let recNew : MatterRec :=
        { ref := h.ref
          id := h.readableId.getD ""
          sha256 := h.sha256
          name := h.matterName.getD ""
          title := h.matterTitle.getD ""
          team := matterTeamOf h st
          parent := saidMatterParent h
          serves := dedupStrings h.matterServes
          tags := dedupStrings h.matterTags
          status := "open"
          closed := false }
      ms ++ [recNew]
    else ms
  | some named =>
    match localMatterRef recordId named with
    | none => ms
    | some loc =>
      if (lookupMatter ms loc).isNone then ms
      else
        updateMatterInList ms loc fun x =>
          let status' := h.matterStatus.getD x.status
          let closed' := x.closed || (h.matterStatus == some "closed")
          let title' := h.matterTitle.getD x.title
          let name' := h.matterName.getD x.name
          let parent' := if h.matterParent.isSome then saidMatterParent h else x.parent
          let addServes := (dedupStrings h.matterServes).filter (fun v => !x.serves.contains v)
          let addTags := (dedupStrings h.matterTags).filter (fun v => !x.tags.contains v)
          { x with
            status := status'
            closed := closed'
            title := title'
            name := name'
            parent := parent'
            serves := x.serves ++ addServes
            tags := x.tags ++ addTags }

/-- `define.grant-in-force`: matches `Kernel3.grantInForce` directly. -/
def grantInForce (ms : List MatterRec) (untilMatter : Option String) : Bool :=
  match untilMatter with
  | none => true
  | some u =>
    match lookupMatter ms u with
    | none => false
    | some m => !m.closed

def actNameOfRight : String → String
  | "open" => "matter.open"
  | "close" => "matter.close"
  | _ => "matter.triage"

def matterAsks (h : HailInput) (st : GovBody) (ms : List MatterRec) (recordId : String) :
    List (String × Option String) :=
  match h.matter with
  | none =>
    if h.matterName.isNone then []
    else
      let team := matterTeamOf h st
      [("open", team)] ++ (if h.matterTags.contains "security" then [("security", team)] else [])
  | some named =>
    match localMatterRef recordId named >>= lookupMatter ms with
    | none => []
    | some x =>
      let r1 := match h.matterStatus with
        | some s => if s != x.status then [("close", x.team)] else []
        | none => []
      let titleDiff := match h.matterTitle with | some v => v != x.title | none => false
      let nameDiff := match h.matterName with | some v => v != x.name | none => false
      let parentDiff := h.matterParent.isSome && saidMatterParent h != x.parent
      let r2 := if titleDiff || nameDiff || parentDiff then [("change", x.team)] else []
      let newTags := h.matterTags.filter (fun v => !x.tags.contains v)
      let newServes := h.matterServes.any (fun v => !x.serves.contains v)
      let nonSecTag := newTags.any (fun v => v != "security")
      let r3 := if newServes || nonSecTag then [("change", x.team)] else []
      let r4 := if newTags.contains "security" then [("security", x.team)] else []
      (r1 ++ r2 ++ r3 ++ r4).foldl (fun acc item => if acc.contains item then acc else acc ++ [item]) []

def matterGrantsFor (st : GovBody) (who right : String) (team : Option String) : List GrantEntry :=
  let (grants, reach) :=
    if isPersonAddr who then
      match st.findPerson (personNameOf who) with
      | some p => (p.grants, p.teams)
      | none => ([], [])
    else
      match st.findBot who with
      | some b =>
        let home := teamPrefixOf who
        let r := if (st.findTeam home).isSome then [home] else []
        (b.grants, r)
      | none => ([], [])
  let neededAct := actNameOfRight right
  grants.filter fun g =>
    g.act == neededAct &&
    (st.kind != .org ||
      match team with
      | none => false
      | some t =>
        let scope := g.inTeams.getD reach
        scope.contains t)

def matterByRole (st : GovBody) (who right : String) : Bool :=
  if right == "open" && st.kind != .org then true
  else if isOwner st who || isHost st who then true
  else if right == "security" then
    match st.teams.find? (fun t => t.isAudit) with
    | some auditTeam => auditTeam.principal == some who
    | none => false
  else false

def fMatterShape (h : HailInput) (recordId : String) : Bool :=
  match h.matter with
  | none =>
    !hasAnyMatterKey h ||
    (h.matterName.isSome && h.matterTitle.isSome &&
     (h.matterStatus.isNone || h.matterStatus == some "open"))
  | some named =>
    if h.matterTeam.isSome || h.marker == some "PROFILE" then false
    else (localMatterRef recordId named).isSome || !hasAnyMatterKey h

def fMatterKnown (h : HailInput) (ms : List MatterRec) (recordId : String) : Bool :=
  let mRef := match h.matter >>= localMatterRef recordId with | some r => [r] | none => []
  let pRef := match saidMatterParent h with | some p => [p] | none => []
  (mRef ++ pRef ++ h.matterServes).all fun r => (lookupMatter ms r).isSome

def fCollaboratorScope (h : HailInput) (st : GovBody) (recordId : String) : Bool :=
  if st.kind != .channel || h.marker == some "PROFILE" then true
  else
    let who :=
      if isPersonAddr h.sender then h.sender
      else match st.findBot h.sender with | some b => b.answeredBy | none => ""
    match if isPersonAddr who then st.findPerson (personNameOf who) else none with
    | none => true
    | some p =>
      if p.standing != some "collaborator" then true
      else
        match p.matters with
        | none => true
        | some allowed =>
          match h.matter >>= localMatterRef recordId with
          | some loc => allowed.contains loc
          | none => false

def fMatterTeam (h : HailInput) (st : GovBody) : Bool :=
  if h.matter.isSome || h.matterName.isNone then true
  else if st.kind != .org then h.matterTeam.isNone
  else
    match matterTeamOf h st with
    | some t => (st.findTeam t).isSome
    | none => false

def fMatterAct (h : HailInput) (st : GovBody) (ms : List MatterRec) (recordId : String) : Bool :=
  (matterAsks h st ms recordId).all fun (right, team) =>
    matterByRole st h.sender right || !(matterGrantsFor st h.sender right team).isEmpty

def fMatterActInForce (h : HailInput) (st : GovBody) (ms : List MatterRec) (recordId : String) : Bool :=
  (matterAsks h st ms recordId).all fun (right, team) =>
    matterByRole st h.sender right ||
    (matterGrantsFor st h.sender right team).any (fun g => grantInForce ms g.untilMatter)

def fMatterNew (h : HailInput) (ms : List MatterRec) (recordId : String) : Bool :=
  match h.matterName with
  | none => true
  | some name =>
    match h.matter with
    | none =>
      let shortId := takeRight 6 (h.readableId.getD "")
      !(ms.any (fun x => x.name == name || takeRight 6 x.id == shortId))
    | some named =>
      match localMatterRef recordId named >>= lookupMatter ms with
      | some cur => cur.name == name || !(ms.any (fun x => x.name == name))
      | none => !(ms.any (fun x => x.name == name))

/-- Fuel-bounded BFS checking whether `start` reaches `target` in `ms` (`define.matter-no-cycle`).
    Each step pops one unvisited node from `ms` (so fuel `ms.length + 2` visits every node). -/
def leadsTo (ms : List MatterRec) (target start : String) : Bool :=
  go (ms.length + 2) [start] [start]
where
  go : Nat → List String → List String → Bool
    | 0, _, _ => false
    | _, _, [] => false
    | fuel + 1, seen, ref :: todo =>
      if ref == target then true
      else
        match lookupMatter ms ref with
        | none => go fuel seen todo
        | some y =>
          let nexts := (match y.parent with | some p => [p] | none => []) ++ y.serves
          let fresh := nexts.filter (fun n => !seen.contains n)
          go fuel (seen ++ fresh) (fresh ++ todo)

def fMatterNoCycle (h : HailInput) (ms : List MatterRec) (recordId : String) : Bool :=
  let mine :=
    match h.matter with
    | none => h.ref
    | some named => (localMatterRef recordId named).getD ""
  let (curParent, curServes) :=
    match lookupMatter ms mine with
    | some x => (x.parent, x.serves)
    | none => (none, [])
  let newParents := match saidMatterParent h with
    | some p => if some p != curParent then [p] else []
    | none => []
  let newServes := h.matterServes.filter (fun r => !curServes.contains r)
  !((newParents ++ newServes).any (leadsTo ms mine))

/-- Judge `rule.matter`: returns `none` if all 8 facts hold, else `some (code, fact)`. -/
def judgeMatter (h : HailInput) (st : GovBody) (ms : List MatterRec) (recordId : String) :
    Option (String × String) :=
  if !fMatterShape h recordId then some ("h-matter-form", "matter-shape")
  else if !fMatterKnown h ms recordId then some ("h-matter-unknown", "matter-known")
  else if !fCollaboratorScope h st recordId then some ("h-collaborator-scope", "collaborator-scope")
  else if !fMatterTeam h st then some ("h-matter-team", "matter-team")
  else if !fMatterAct h st ms recordId then some ("h-matter-act", "matter-act")
  else if !fMatterActInForce h st ms recordId then some ("h-grant-ended", "matter-act-in-force")
  else if !fMatterNew h ms recordId then some ("h-matter-duplicate", "matter-new")
  else if !fMatterNoCycle h ms recordId then some ("h-matter-cycle", "matter-no-cycle")
  else none

/-- Recompute `define.matters-there` at landing index `p` from counting hails that have not fallen before `p`. -/
def mattersAt (landed : Array LandedHail) (before : List (Nat × (LandedHail × GovBody)))
    (counts : List (Nat × Bool)) (fellAt : List (Nat × Nat)) (recordId : String) (p : Nat) :
    List MatterRec :=
  counts.foldl (fun ms (y, ok) =>
    if y < p && ok && !(match lookupNat fellAt y with | some fa => fa < p | none => false) then
      match landed[y]?, lookupNat before y with
      | some lh, some (_, stDoc) => applyMatterDoes ms lh stDoc recordId
      | _, _ => ms
    else ms) []

-- ============================================================================
-- 10b. Pass 5: Asks, Decisions, Stops, Presence, Sessions & Usage (`pass.asks`)
-- ============================================================================

private def strEndsWith (s sfx : String) : Bool :=
  let sc := s.toList
  let tc := sfx.toList
  tc.length ≤ sc.length && sc.drop (sc.length - tc.length) == tc

private def dropRightStr (n : Nat) (s : String) : String :=
  let cs := s.toList
  String.ofList (cs.take (cs.length - n))

private def dropLeftStr (n : Nat) (s : String) : String :=
  String.ofList (s.toList.drop n)

private def strContainsSub (s sub : String) : Bool :=
  let sc := s.toList
  let tc := sub.toList
  let rec go : List Char → Bool
    | [] => tc.isEmpty
    | c :: cs => listStartsWith tc (c :: cs) || go cs
  go sc

private def splitCommaSpace (s : String) : List String :=
  if s.isEmpty then []
  else go s.toList [] []
where
  go : List Char → List Char → List String → List String
    | [], cur, acc => (String.ofList cur.reverse :: acc).reverse
    | ',' :: ' ' :: rest, cur, acc => go rest [] (String.ofList cur.reverse :: acc)
    | c :: rest, cur, acc => go rest (c :: cur) acc

private def firstSpaceTok (s : String) : String :=
  String.ofList (s.toList.takeWhile (· != ' '))

private def splitDot (s : String) : String × String :=
  let cs := s.toList
  let before := cs.takeWhile (· != '.')
  let rest := cs.drop before.length
  match rest with
  | '.' :: tail => (String.ofList before, String.ofList tail)
  | _ => (s, "")

/-- `define.addressees`: deduplicated addresses of `to`, each stripped of any session suffix. -/
def toOf (h : HailInput) : List String :=
  let raw := h.toRaw.getD ""
  if raw.isEmpty then []
  else
    (splitCommaSpace raw).foldl (fun acc entry =>
      let who := firstSpaceTok entry
      if !who.isEmpty && !acc.contains who then acc ++ [who] else acc) []

/-- Pure RFC 3339 timestamp parser to UTC epoch nanoseconds (exact total arithmetic, Init only). -/
private def parseNatDigits (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else cs.foldlM (fun acc c =>
    if '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat then
      some (acc * 10 + (c.toNat - '0'.toNat))
    else none) 0

private def parseFracNanos (cs : List Char) : Option Nat :=
  let digits := cs.take 9
  let rec go (xs : List Char) (acc : Nat) (count : Nat) : Option Nat :=
    match xs with
    | [] =>
      let rec mul10 : Nat → Nat → Nat
        | 0, v => v
        | k + 1, v => mul10 k (v * 10)
      some (mul10 (9 - count) acc)
    | c :: rest =>
      if '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat then
        go rest (acc * 10 + (c.toNat - '0'.toNat)) (count + 1)
      else none
  if cs.isEmpty then none else go digits 0 0

private def daysFromCivil (y m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then Int.ofNat y - 1 else Int.ofNat y
  let era : Int := if y' ≥ 0 then y' / 400 else (y' - 399) / 400
  let yoe : Int := y' - era * 400
  let mp : Int := if m > 2 then Int.ofNat m - 3 else Int.ofNat m + 9
  let doy : Int := (153 * mp + 2) / 5 + Int.ofNat d - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

def parseInstantNanos (s : String) : Option Int :=
  let cs := s.toList
  if cs.length < 20 then none
  else
    let yStr := cs.take 4
    let mStr := (cs.drop 5).take 2
    let dStr := (cs.drop 8).take 2
    let hhStr := (cs.drop 11).take 2
    let mmStr := (cs.drop 14).take 2
    let ssStr := (cs.drop 17).take 2
    match parseNatDigits yStr, parseNatDigits mStr, parseNatDigits dStr,
          parseNatDigits hhStr, parseNatDigits mmStr, parseNatDigits ssStr with
    | some y, some m, some d, some hh, some mm, some ss =>
      let rest0 := cs.drop 19
      let (nanosOpt, rest1) :=
        match rest0 with
        | '.' :: afterDot =>
          let frac := afterDot.takeWhile (fun c => '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat)
          (parseFracNanos frac, afterDot.drop frac.length)
        | _ => (some 0, rest0)
      match nanosOpt with
      | none => none
      | some nanos =>
        let offSecOpt : Option Int :=
          match rest1 with
          | ['Z'] | ['z'] => some 0
          | '+' :: oh1 :: oh2 :: ':' :: om1 :: om2 :: [] =>
            match parseNatDigits [oh1, oh2], parseNatDigits [om1, om2] with
            | some oh, some om => some (Int.ofNat (oh * 3600 + om * 60))
            | _, _ => none
          | '-' :: oh1 :: oh2 :: ':' :: om1 :: om2 :: [] =>
            match parseNatDigits [oh1, oh2], parseNatDigits [om1, om2] with
            | some oh, some om => some (-(Int.ofNat (oh * 3600 + om * 60)))
            | _, _ => none
          | _ => none
        match offSecOpt with
        | none => none
        | some offSec =>
          let days := daysFromCivil y m d
          let secs : Int := days * 86400 + Int.ofNat (hh * 3600 + mm * 60 + ss) - offSec
          some (secs * 1000000000 + Int.ofNat nanos)
    | _, _, _, _, _, _ => none

def instantGe (a b : Option String) : Bool :=
  match a >>= parseInstantNanos, b >>= parseInstantNanos with
  | some ta, some tb => ta ≥ tb
  | _, _ => false

def readAsMarker (h : HailInput) : String :=
  if h.isKnownMarker then h.marker.getD "INFORMATION" else "INFORMATION"

def isWithdrawableMarker (m : String) : Bool :=
  m == "INFORMATION" || m == "ADVICE" || m == "WARNING" || m == "QUESTION" ||
  m == "ANSWER" || m == "REQUEST" || m == "STOP"

def isDecisionAsk (h : HailInput) : Bool :=
  let toStr := h.toRaw.getD ""
  h.marker == some "QUESTION" &&
  (toStr == "owner" || (h.hasKind && isPersonAddr toStr && !strContainsSub toStr ", "))

def hailWithdraws (h : HailInput) : Bool :=
  !h.supersedes.isEmpty && isWithdrawableMarker (readAsMarker h)

def decisionCloses (h : HailInput) : Bool :=
  let ans := h.answer.getD ""
  ans == "yes" || ans == "no" || ans == "words" || strStartsWith ans "option "

def decisionAllows (h : HailInput) : Bool :=
  let ans := h.answer.getD ""
  ans == "yes" || strStartsWith ans "option "

def thingOf (recordId value : String) : String :=
  match splitFirstSlash value with
  | some (first, rest) =>
    if !rest.isEmpty && !(rest.toList.contains '/') && first == recordId then rest else value
  | none => value

/-- `define.turns`: compute the turn index of every landed file within its commit. -/
def computeTurns (landed : Array LandedHail) (place : List (String × Nat)) : Array Nat :=
  go landed.size 0 #[]
where
  go : Nat → Nat → Array Nat → Array Nat
    | 0, _, acc => acc
    | fuel + 1, x, acc =>
      if h : x < landed.size then
        let lh := landed[x]
        let t :=
          if lh.spent then 0
          else
            let mates := (parentIndices place lh).filterMap fun pIdx =>
              match landed[pIdx]?, acc[pIdx]? with
              | some pLh, some pTurn =>
                if pLh.commitIdx == lh.commitIdx then some pTurn else none
              | _, _ => none
            if mates.isEmpty then 0 else 1 + mates.foldl max 0
        go fuel (x + 1) (acc.push t)
      else acc

def turnBeforeIdx (landed : Array LandedHail) (turns : Array Nat) (y x : Nat) : Bool :=
  match landed[y]?, landed[x]? with
  | some ly, some lx =>
    Kernel4.turnBefore (ly.commitIdx, turns.getD y 0) (lx.commitIdx, turns.getD x 0)
  | _, _ => false

def stateFound (landed : Array LandedHail) (turns : Array Nat)
    (standing : List (LandedHail × GovBody)) (fallback : LandedHail × GovBody) (x : Nat) :
    LandedHail × GovBody :=
  standing.foldl (fun cur entry =>
    if turnBeforeIdx landed turns entry.1.atIdx x then entry else cur) fallback

def mattersFound (landed : Array LandedHail) (turns : Array Nat)
    (before : List (Nat × (LandedHail × GovBody)))
    (counts : List (Nat × Bool)) (fellAt : List (Nat × Nat)) (recordId : String) (x : Nat) :
    List MatterRec :=
  counts.foldl (fun ms (y, ok) =>
    if turnBeforeIdx landed turns y x && ok &&
       !(match lookupNat fellAt y with | some fa => turnBeforeIdx landed turns fa x | none => false) then
      match landed[y]?, lookupNat before y with
      | some lh, some (_, stDoc) => applyMatterDoes ms lh stDoc recordId
      | _, _ => ms
    else ms) []

-- State structures for `pass.asks`
structure SeenHailRec where
  sender : String
  marker : String
  withdrawn : Bool
  to : List String
  deriving DecidableEq, Repr

structure OwedEntry where
  id : String
  sha256 : String
  sender : String
  isRequest : Bool
  dueBy : Option String
  debts : List (String × List String)
  deriving DecidableEq, Repr

structure AskRec where
  id : String
  sha256 : String
  sender : String
  to : String
  kind : Option String
  raisedBy : Option String
  decideBy : Option String
  options : List String
  re : List String
  forTeam : Option String
  matter : Option String
  taker : Option String
  state : String
  decision : Option String
  deriving DecidableEq, Repr

structure DecRec where
  ask : String
  sender : String
  to : List String
  scope : String
  allows : Bool
  isYes : Bool
  claim : Option String
  lapsed : Bool
  deriving DecidableEq, Repr

structure StopRec where
  id : String
  sha256 : String
  subjects : List String
  deriving DecidableEq, Repr

structure RunningRec where
  sid : String
  id : String
  sha256 : String
  holds : List (String × Nat)
  atIdx : Nat
  deriving DecidableEq, Repr

structure UsageRec where
  id : String
  sha256 : String
  bot : String
  session : String
  byWho : String
  body : UsageBody
  withdrawn : Bool
  atIdx : Nat
  matter : Option String
  re : List String
  atTime : String
  deriving DecidableEq, Repr

structure AskReplayState where
  asks : List (String × AskRec)
  decs : List (String × DecRec)
  seen : List (String × SeenHailRec)
  owed : List (String × OwedEntry)
  stops : List (String × StopRec)
  away : Bool
  run : List (String × List RunningRec)
  ended : List (String × List String)
  usage : List (String × UsageRec)
  deriving Repr

def emptyAskState : AskReplayState :=
  { asks := [], decs := [], seen := [], owed := [], stops := [],
    away := false, run := [], ended := [], usage := [] }

def removeStr {α : Type} (xs : List (String × α)) (k : String) : List (String × α) :=
  xs.filter (fun p => p.1 != k)

def updateStr {α : Type} (xs : List (String × α)) (k : String) (f : α → α) : List (String × α) :=
  xs.map fun (k', v) => if k' == k then (k', f v) else (k', v)

def owedForMarker (m : String) : Option String :=
  match m with
  | "QUESTION" => some "answer"
  | "REQUEST" => some "wilco"
  | "STOP" => some "done"
  | _ => none

def closesForMarker (m : String) : Option (List String) :=
  match m with
  | "RECEIVED" => some ["received"]
  | "ANSWER" => some ["received", "answer"]
  | "WILCO" => some ["received"]
  | "DONE" => some ["received", "wilco", "done"]
  | "DECISION" => some ["received"]
  | "DECLINED" => some []
  | _ => none

/-- `define.session-ends-with`: trim running sessions at a standing governing commit boundary. -/
def govEnds (landed : Array LandedHail) (turns : Array Nat) (s : AskReplayState) (doc : GovBody) :
    AskReplayState :=
  let (run', ended') :=
    s.run.foldl (fun (accRun, accEnd) (bot, sessions) =>
      let room : Nat := match doc.findBot bot with | some b => b.sessions | none => 0
      let sorted := sortBy (fun a b =>
        let ca := (landed[a.atIdx]?).map (·.commitIdx) |>.getD 0
        let cb := (landed[b.atIdx]?).map (·.commitIdx) |>.getD 0
        let ta := turns.getD a.atIdx 0
        let tb := turns.getD b.atIdx 0
        Kernel4.turnBefore (ca, ta) (cb, tb)) sessions
      let kept := sorted.take room
      let dropped := sorted.drop room
      let prevEnded := (lookupAssoc accEnd bot).getD []
      let newEnded := dropped.foldl (fun es r => if es.contains r.sid then es else es ++ [r.sid]) prevEnded
      let accRun' := if kept.isEmpty then accRun else upsertStr accRun bot kept
      let accEnd' := if dropped.isEmpty then accEnd else upsertStr accEnd bot newEnded
      (accRun', accEnd')) ([], s.ended)
  { s with run := run', ended := ended' }

/-- `ask_does`: apply one counting hail of `pass.asks`. -/
def applyAskDoes (s : AskReplayState) (lh : LandedHail) (st : GovBody) (recordId : String)
    (there : List String) (held : List (String × List (String × List String))) : AskReplayState :=
  let h := lh.input
  let target : Option String :=
    match h.re with
    | [r] => if there.contains r then some r else none
    | _ => none
  let kind := readAsMarker h
  let tos := toOf h
  -- Record hail in `w`
  let seen1 := upsertStr s.seen h.ref { sender := h.sender, marker := kind, withdrawn := false, to := tos }
  -- Withdrawal
  let (seen2, asks1, stops1, owed1) :=
    match h.supersedes with
    | gone :: _ =>
      if hailWithdraws h && there.contains gone && (lookupAssoc seen1 gone).isSome then
        let seen' := updateStr seen1 gone (fun r => { r with withdrawn := true })
        let asks' := updateStr s.asks gone (fun a =>
          if a.state == "open" then { a with state := "withdrawn", taker := none } else a)
        (seen', asks', removeStr s.stops gone, removeStr s.owed gone)
      else (seen1, s.asks, s.stops, s.owed)
    | [] => (seen1, s.asks, s.stops, s.owed)
  -- Owed creation
  let askedList : List String :=
    (if h.receipt == some "received" then ["received"] else []) ++
    (if isDecisionAsk h then [] else match owedForMarker kind with | some w => [w] | none => [])
  let owed2 :=
    if askedList.isEmpty then owed1
    else
      upsertStr owed1 h.ref
        { id := h.readableId.getD "", sha256 := h.sha256, sender := h.sender,
          isRequest := kind == "REQUEST", dueBy := h.dueBy,
          debts := tos.map (fun who => (who, askedList)) }
  -- Owed closing
  let owed3 :=
    match h.marker >>= closesForMarker with
    | none => owed2
    | some closedSet =>
      let mStr := h.marker.getD ""
      h.re.foldl (fun accO ref =>
        if !there.contains ref then accO
        else
          match lookupAssoc accO ref with
          | none => accO
          | some oe =>
            let whoOpt : Option String :=
              if (lookupAssoc oe.debts h.sender).isSome then some h.sender
              else if (lookupAssoc oe.debts "owner").isSome && isOwner st h.sender then some "owner"
              else none
            let whoOpt2 :=
              match whoOpt, lookupAssoc stops1 ref with
              | some who, some stopRec =>
                let botHeld := (lookupAssoc held h.sender).getD []
                let holders := botHeld.filterMap fun (sid, hs) =>
                  if hs.any (fun m => stopRec.subjects.contains m) then some sid else none
                if holders.isEmpty || (match h.session with | some hs => holders.contains hs | none => false) then
                  some who
                else none
              | w, _ => w
            match whoOpt2 with
            | none => accO
            | some who =>
              let debts' := updateStr oe.debts who fun ds =>
                if mStr == "DECLINED" then []
                else
                  ds.filterMap fun w =>
                    if closedSet.contains w then none
                    else if w == "wilco" && mStr == "WILCO" then some "done"
                    else some w
              upsertStr accO ref { oe with debts := debts' }) owed2
  -- EXPIRE closes owed debts on target
  let owed4 :=
    if h.marker == some "EXPIRE" then
      match target with
      | some t => updateStr owed3 t (fun oe => { oe with debts := [] })
      | none => owed3
    else owed3
  -- Ask / Decision / Expire / Wilco / Take-up / Stop / Presence effects
  let (asks2, decs2, stops2, away2) :=
    if isDecisionAsk h then
      let aNew : AskRec :=
        { id := h.readableId.getD "", sha256 := h.sha256, sender := h.sender,
          to := tos.headD "", kind := h.kind, raisedBy := h.raisedBy,
          decideBy := h.decideBy, options := h.options, re := h.re,
          forTeam := h.forTeam, matter := h.matter >>= localMatterRef recordId,
          taker := none, state := "open", decision := none }
      (upsertStr asks1 h.ref aNew, s.decs, stops1, s.away)
    else if h.marker == some "DECISION" then
      match target with
      | some t =>
        if (lookupAssoc asks1 t).isSome then
          let dNew : DecRec :=
            { ask := t, sender := h.sender, to := tos,
              scope := h.scope.getD "once", allows := decisionAllows h,
              isYes := h.answer == some "yes", claim := none, lapsed := false }
          let asks' := updateStr asks1 t fun x =>
            let x1 :=
              if decisionCloses h then { x with state := "closed", decision := some h.ref }
              else if !h.supersedes.isEmpty then { x with state := "open", decision := none }
              else x
            if isOwner st h.sender then { x1 with taker := none } else x1
          (asks', upsertStr s.decs h.ref dNew, stops1, s.away)
        else (asks1, s.decs, stops1, s.away)
      | none => (asks1, s.decs, stops1, s.away)
    else if h.marker == some "EXPIRE" then
      match target with
      | some t =>
        if (lookupAssoc asks1 t).isSome then
          (updateStr asks1 t (fun a => { a with state := "expired", taker := none }), s.decs, stops1, s.away)
        else if (lookupAssoc s.decs t).isSome then
          (asks1, updateStr s.decs t (fun d => { d with lapsed := true }), stops1, s.away)
        else (asks1, s.decs, stops1, s.away)
      | none => (asks1, s.decs, stops1, s.away)
    else if h.marker == some "WILCO" then
      match target >>= lookupAssoc s.decs with
      | some d =>
        if d.scope == "once" then
          (asks1, updateStr s.decs (target.getD "") (fun dr => { dr with claim := some h.ref }), stops1, s.away)
        else (asks1, s.decs, stops1, s.away)
      | none => (asks1, s.decs, stops1, s.away)
    else if h.takeUp.isSome then
      let tu := h.takeUp.getD ""
      if there.contains tu && (lookupAssoc asks1 tu).isSome then
        (updateStr asks1 tu (fun a => { a with taker := some h.sender }), s.decs, stops1, s.away)
      else (asks1, s.decs, stops1, s.away)
    else if h.handBack.isSome then
      let hb := h.handBack.getD ""
      if there.contains hb && (lookupAssoc asks1 hb).isSome then
        (updateStr asks1 hb (fun a => { a with taker := none }), s.decs, stops1, s.away)
      else (asks1, s.decs, stops1, s.away)
    else if h.marker == some "STOP" then
      let stp : StopRec := { id := h.readableId.getD "", sha256 := h.sha256,
                             subjects := h.subjects.map (thingOf recordId) }
      (asks1, s.decs, upsertStr stops1 h.ref stp, s.away)
    else if h.marker == some "AWAY" || h.marker == some "BACK" then
      (asks1, s.decs, stops1, h.marker == some "AWAY")
    else (asks1, s.decs, stops1, s.away)
  -- Session & Usage effects
  let bot := h.bot.getD ""
  let sid := h.sessionHdr.getD ""
  let (run2, ended2, usage2) :=
    if h.marker == some "START" then
      let cur := (lookupAssoc s.run bot).getD []
      let recNew : RunningRec := { sid := sid, id := h.readableId.getD "", sha256 := h.sha256, holds := [], atIdx := lh.atIdx }
      let cur' := cur.filter (fun r => r.sid != sid) ++ [recNew]
      (upsertStr s.run bot cur', s.ended, s.usage)
    else if h.marker == some "END" || h.marker == some "FORCED END" then
      let cur := (lookupAssoc s.run bot).getD []
      if cur.any (fun r => r.sid == sid) then
        let cur' := cur.filter (fun r => r.sid != sid)
        let run' := if cur'.isEmpty then removeStr s.run bot else upsertStr s.run bot cur'
        let prevEnd := (lookupAssoc s.ended bot).getD []
        let end' := if prevEnd.contains sid then prevEnd else prevEnd ++ [sid]
        (run', upsertStr s.ended bot end', s.usage)
      else (s.run, s.ended, s.usage)
    else if h.marker == some "CLAIM" then
      let cur := (lookupAssoc s.run bot).getD []
      let mVal := thingOf recordId (h.matter.getD "")
      let cur' := cur.map fun r =>
        if r.sid == sid then
          if (lookupAssoc r.holds mVal).isSome then r
          else { r with holds := r.holds ++ [(mVal, lh.atIdx)] }
        else r
      (upsertStr s.run bot cur', s.ended, s.usage)
    else if h.marker == some "RELEASE" then
      let cur := (lookupAssoc s.run bot).getD []
      let mVal := thingOf recordId (h.matter.getD "")
      let cur' := cur.map fun r =>
        if r.sid == sid then { r with holds := removeStr r.holds mVal } else r
      (upsertStr s.run bot cur', s.ended, s.usage)
    else if h.marker == some "USAGE" then
      match h.usageBody with
      | none => (s.run, s.ended, s.usage)
      | some ub =>
        let u1 :=
          match h.supersedes with
          | supRef :: _ =>
            if there.contains supRef && (lookupAssoc s.usage supRef).isSome then
              updateStr s.usage supRef (fun u => { u with withdrawn := true })
            else s.usage
          | [] => s.usage
        let uNew : UsageRec :=
          { id := h.readableId.getD "", sha256 := h.sha256, bot := bot, session := sid,
            byWho := h.sender, body := ub, withdrawn := false, atIdx := lh.atIdx,
            matter := h.matter.map (thingOf recordId),
            re := h.re.filter (· != "none"), atTime := h.writtenAt.getD "" }
        (s.run, s.ended, upsertStr u1 h.ref uNew)
    else (s.run, s.ended, s.usage)
  { asks := asks2, decs := decs2, seen := seen2, owed := owed4, stops := stops2,
    away := away2, run := run2, ended := ended2, usage := usage2 }

/-- Reconstruct `define.asks-there` at index `p` (with `p = n` giving final end-of-record state). -/
def asksAt (landed : Array LandedHail) (turns : Array Nat)
    (standing : List (LandedHail × GovBody)) (fallback : LandedHail × GovBody)
    (acounts : List (Nat × Bool)) (fellAt : List (Nat × Nat)) (recordId : String) (p : Nat) :
    AskReplayState :=
  let n := landed.size
  let mineCommit : Option Nat := (landed[p]?).map (·.commitIdx)
  -- `ends`: commitIdx ↦ last standing gov doc in commits strictly before `mineCommit`
  let ends0 : List (Nat × GovBody) :=
    standing.foldl (fun acc (g, gDoc) =>
      if g.atIdx > 0 && (match mineCommit with | none => true | some mc => g.commitIdx < mc) then
        upsertNat acc g.commitIdx gDoc
      else acc) []
  let endsSorted := sortBy (fun a b => a.1 < b.1) ends0
  let ysSorted := sortBy (fun a b =>
    let ca := (landed[a.1]?).map (·.commitIdx) |>.getD 0
    let cb := (landed[b.1]?).map (·.commitIdx) |>.getD 0
    let ta := turns.getD a.1 0
    let tb := turns.getD b.1 0
    if ca != cb then ca < cb else if ta != tb then ta < tb else a.1 < b.1) acounts
  let (stAfterLoop, endsRem, _, _, _) :=
    ysSorted.foldl (fun (stAcc, endsAcc, lastTurn, thereAcc, heldAcc) (y, ok) =>
      match landed[y]? with
      | none => (stAcc, endsAcc, lastTurn, thereAcc, heldAcc)
      | some lh =>
        -- Flush `govEnds` for all standing governing commits strictly before `lh.commitIdx`
        let toFlush := endsAcc.filter (fun e => e.1 < lh.commitIdx)
        let endsLeft := endsAcc.filter (fun e => !(e.1 < lh.commitIdx))
        let st1 := toFlush.foldl (fun s (_, doc) => govEnds landed turns s doc) stAcc
        let curTurn := (lh.commitIdx, turns.getD y 0)
        let (last', there', held') :=
          if lastTurn != some curTurn then
            let th := st1.seen.map Prod.fst
            let hl := st1.run.map fun (b, rs) => (b, rs.map fun r => (r.sid, r.holds.map Prod.fst))
            (some curTurn, th, hl)
          else (lastTurn, thereAcc, heldAcc)
        let fellBeforeP :=
          match lookupNat fellAt y with
          | some fa => p >= n || turnBeforeIdx landed turns fa p
          | none => false
        let st2 :=
          if ok && !fellBeforeP then
            let stDoc := (stateFound landed turns standing fallback y).2
            applyAskDoes st1 lh stDoc recordId there' held'
          else st1
        (st2, endsLeft, last', there', held')) (emptyAskState, endsSorted, none, [], [])
  endsRem.foldl (fun s (_, doc) => govEnds landed turns s doc) stAfterLoop

/-- `define.stop-does`: STOP refs currently lifted by an in-force, unlapsed `yes` decision to an `allow-once` ask. -/
def liftedStops (s : AskReplayState) : List String :=
  s.asks.foldl (fun acc (_, x) =>
    if x.kind == some "allow-once" then
      match x.decision >>= lookupAssoc s.decs with
      | some d => if d.isYes && !d.lapsed then acc ++ x.re else acc
      | none => acc
    else acc) []

/-- `define.expires`, `define.claim-open`: decision usable check. -/
def isDecUsable (s : AskReplayState) (ref : String) : Bool :=
  match lookupAssoc s.decs ref with
  | none => false
  | some d =>
    match lookupAssoc s.asks d.ask with
    | none => false
    | some a => a.decision == some ref && d.allows && !d.lapsed && d.claim.isNone

/-- `define.grant-reach`: whether a grant's `to` pattern list reaches `bot`. -/
def grantReaches (g : GrantEntry) (bot : String) : Bool :=
  let (home, name) := splitDot bot
  g.toPatterns.any fun e =>
    e == bot ||
    (strEndsWith e ".*" && dropRightStr 2 e == home) ||
    (strStartsWith e "*." && dropLeftStr 2 e == name) ||
    (strEndsWith e "-*" && strStartsWith bot (dropRightStr 1 e))

def stopGrantsFor (st : GovBody) (who bot : String) : List GrantEntry :=
  let grants :=
    if isPersonAddr who then
      match st.findPerson (personNameOf who) with | some p => p.grants | none => []
    else
      match st.findBot who with | some b => b.grants | none => []
  grants.filter (fun g => g.act == "hail.stop" && grantReaches g bot)

def stopsByRole (st : GovBody) (who bot : String) : Bool :=
  isOwner st who ||
  (st.kind == .channel &&
    match st.findBot bot with | some b => b.answeredBy == who | none => false)

/-- `define.ask-teams`: teams of an ask (from `for-team` or bot home, plus ancestor matters along `parent`). -/
def askTeams (st : GovBody) (ms : List MatterRec) (x : AskRec) : List String :=
  let bot := x.raisedBy.getD x.sender
  let home := teamPrefixOf bot
  let base : List String :=
    match x.forTeam with
    | some ft => [ft]
    | none => if !isPersonAddr bot && (st.findTeam home).isSome then [home] else []
  let rec climb : Nat → Option String → List String → List String → List String
    | 0, _, _, acc => acc
    | _, none, _, acc => acc
    | fuel + 1, some ref, seen, acc =>
      if seen.contains ref then acc
      else
        match lookupMatter ms ref with
        | none => acc
        | some m =>
          let acc' := match m.team with
            | some t => if acc.contains t then acc else acc ++ [t]
            | none => acc
          climb fuel m.parent (ref :: seen) acc'
  climb (ms.length + 1) x.matter [] base

def overTheAsk (st : GovBody) (ms : List MatterRec) (who : String) (x : AskRec) : Bool :=
  if !isPersonAddr who then false
  else
    match st.findPerson (personNameOf who) with
    | none => false
    | some p =>
      let ts := askTeams st ms x
      p.role == some "member" && p.teams.any (fun t => ts.contains t)

/-- `define.member-scope`: whether `who` oversees `person` directly or transitively via `seen-by`. -/
def overseesPerson (st : GovBody) (who person : String) : Bool :=
  go (st.people.length + 2) [] [personNameOf person]
where
  go : Nat → List String → List String → Bool
    | 0, _, _ => false
    | _, _, [] => false
    | fuel + 1, seen, cur :: todo =>
      let sb := match st.findPerson cur with | some p => p.seenBy | none => []
      if sb.any (fun n => "person." ++ n == who) then true
      else
        let fresh := sb.filter (fun n => !seen.contains n)
        go fuel (seen ++ fresh) (fresh ++ todo)

/-- `define.wake`: whether `who` may start a session of `bot`. -/
def mayWake (st : GovBody) (who bot : String) (ms : List MatterRec) : Bool :=
  match st.findBot bot with
  | none => false
  | some bEntry =>
    if isOwner st who then true
    else if st.kind != .org then
      st.kind == .channel && bEntry.answeredBy == who
    else if who == bot then false
    else
      let isPers := isPersonAddr who
      let (entryOk, grants, persRole, persTeams) :=
        if isPers then
          match st.findPerson (personNameOf who) with
          | some p => (true, p.grants, p.role, p.teams)
          | none => (false, [], none, [])
        else
          match st.findBot who with
          | some b => (true, b.grants, none, [])
          | none => (false, [], none, [])
      if !entryOk then false
      else
        let botHome := teamPrefixOf bot
        let homeTeam := st.findTeam botHome
        let myHome := teamPrefixOf who
        let mineTeam := if isPers then none else st.findTeam myHome
        grants.any fun g =>
          if g.act != "bot.wake" then false
          else if (match g.kinds with | some ks => !(match bEntry.kind with | some bk => ks.contains bk | none => false) | none => false) then false
          else if !grantInForce ms g.untilMatter then false
          else if isPers then
            let scope := g.inTeams.getD persTeams
            persRole == some "member" && scope.contains botHome
          else
            match mineTeam with
            | some mt =>
              if mt.isOrg && mt.principal == some who then
                botHome == myHome || (match homeTeam with | some ht => ht.lead == some bot | none => false)
              else
                mt.lead == some who && botHome == myHome
            | none => false

def usageMay (st : GovBody) (who bot : String) : Bool :=
  if who == bot || isOwner st who then true
  else if st.kind == .channel then
    match st.findBot bot with | some b => b.answeredBy == who | none => false
  else if st.kind != .org then false
  else
    let home := teamPrefixOf bot
    let isFiler := match st.findTeam home with | some t => t.filers.contains who | none => false
    let isMem :=
      if isPersonAddr who then
        match st.findPerson (personNameOf who) with
        | some p => p.role == some "member" && p.teams.contains home
        | none => false
      else false
    isFiler || isMem

/-- Rules of `pass.asks` that judge `h` in order (`ask_rules`). -/
def askRulesFor (h : HailInput) (s : AskReplayState) : List String :=
  let base : List String :=
    if h.marker == some "WILCO" then
      match h.re with
      | [r] =>
        match lookupAssoc s.decs r with
        | some d => if d.scope == "once" then ["claim"] else []
        | none => []
      | _ => []
    else
      let mRule : List String :=
        match h.marker with
        | some "DECISION" => ["decision"]
        | some "EXPIRE" => ["expire"]
        | some "STOP" => ["stop"]
        | some "AWAY" | some "BACK" => ["presence"]
        | some "START" => ["start"]
        | some "END" | some "CLAIM" | some "RELEASE" => ["session"]
        | some "FORCED END" => ["forced-end"]
        | some "USAGE" => ["usage"]
        | _ => []
      let tuRule : List String := if h.takeUp.isSome || h.handBack.isSome then ["take-up"] else []
      mRule ++ tuRule
  base ++ (if hailWithdraws h then ["withdrawal"] else [])

-- Individual facts of all 11 rules of `pass.asks`
def fDecisionNamesAsk (h : HailInput) (s : AskReplayState) : Bool :=
  match h.re with
  | [r] => (lookupAssoc s.asks r).isSome
  | _ => false

def fDecisionDecider (h : HailInput) (st : GovBody) (ms : List MatterRec) (s : AskReplayState) : Bool :=
  match h.re.head? >>= lookupAssoc s.asks with
  | none => false
  | some x =>
    if st.kind != .channel then
      isOwner st h.sender ||
      (st.kind == .org && x.taker == some h.sender && overTheAsk st ms h.sender x)
    else
      x.to == h.sender &&
      (match st.findBot x.sender with | some b => b.answeredBy == h.sender | none => false)

def fDecisionOpen (h : HailInput) (s : AskReplayState) : Bool :=
  match h.re.head? >>= lookupAssoc s.asks with
  | none => false
  | some x =>
    (x.state == "open" || x.state == "closed") &&
    h.supersedes == (match x.decision with | some d => [d] | none => [])

def fDecisionFits (h : HailInput) (s : AskReplayState) : Bool :=
  match h.re.head? >>= lookupAssoc s.asks with
  | none => false
  | some x =>
    if toOf h != [x.sender] then false
    else
      let ans := h.answer.getD ""
      if strStartsWith ans "option " && !x.options.contains (takeRight 1 ans) then false
      else h.scope != some "standing" || x.kind == some "decide"

def fExpireOpen (h : HailInput) (s : AskReplayState) : Bool :=
  match h.re with
  | [target] =>
    match lookupAssoc s.asks target with
    | some a => a.state == "open"
    | none =>
      match lookupAssoc s.decs target with
      | some d => isDecUsable s target && d.scope == "once"
      | none =>
        match lookupAssoc s.owed target with
        | some o => o.isRequest && o.dueBy.isSome && o.debts.any (fun p => !p.2.isEmpty)
        | none => false
  | _ => false

def fExpireMay (h : HailInput) (st : GovBody) (s : AskReplayState) : Bool :=
  let target := h.re.headD ""
  let over := isOwner st h.sender || isHost st h.sender
  match lookupAssoc s.asks target with
  | some x =>
    (over || h.sender == x.sender || some h.sender == x.raisedBy || h.sender == x.to) &&
    instantGe h.writtenAt x.decideBy
  | none =>
    match lookupAssoc s.decs target with
    | some d => over || h.sender == d.sender
    | none =>
      match lookupAssoc s.owed target with
      | some o => (over || h.sender == o.sender) && instantGe h.writtenAt o.dueBy
      | none => false

def fClaimOpen (h : HailInput) (s : AskReplayState) : Bool :=
  isDecUsable s (h.re.headD "")

def fClaimBy (h : HailInput) (s : AskReplayState) : Bool :=
  match h.re.head? >>= lookupAssoc s.decs with
  | some d => [h.sender] == d.to
  | none => false

def fStopAct (h : HailInput) (st : GovBody) : Bool :=
  let tos := toOf h
  !tos.isEmpty && tos.all fun b =>
    (st.findBot b).isSome && (stopsByRole st h.sender b || !(stopGrantsFor st h.sender b).isEmpty)

def fStopActInForce (h : HailInput) (st : GovBody) (ms : List MatterRec) : Bool :=
  (toOf h).all fun b =>
    stopsByRole st h.sender b || (stopGrantsFor st h.sender b).any (fun g => grantInForce ms g.untilMatter)

def fPresenceMay (h : HailInput) (st : GovBody) : Bool :=
  match st.teams.find? (fun t => t.isOrg) with
  | none => false
  | some orgTeam =>
    isOwner st h.sender &&
    (match orgTeam.principal with | some p => toOf h == [p] | none => false)

def fTakeUpOpen (h : HailInput) (s : AskReplayState) : Bool :=
  let isTu := h.takeUp.isSome
  let ref := if isTu then h.takeUp.getD "" else h.handBack.getD ""
  match lookupAssoc s.asks ref with
  | none => false
  | some x =>
    x.state == "open" &&
    x.taker == (if isTu then none else some h.sender)

def fTakeUpScope (h : HailInput) (st : GovBody) (ms : List MatterRec) (s : AskReplayState) : Bool :=
  if h.takeUp.isNone then true
  else
    match h.takeUp >>= lookupAssoc s.asks with
    | none => false
    | some x =>
      st.kind == .org && overTheAsk st ms h.sender x &&
      (!isPersonAddr x.sender || overseesPerson st h.sender x.sender)

def fWithdrawsOwn (h : HailInput) (s : AskReplayState) : Bool :=
  match h.supersedes with
  | [supRef] =>
    match lookupAssoc s.seen supRef with
    | none => false
    | some x =>
      x.sender == h.sender && isWithdrawableMarker x.marker && !x.withdrawn &&
      (match lookupAssoc s.asks supRef with | some a => a.state == "open" | none => true)
  | _ => false

def fStartBot (h : HailInput) (st : GovBody) : Bool :=
  match h.bot with | some b => (st.findBot b).isSome | none => false

def fStartMay (h : HailInput) (st : GovBody) (ms : List MatterRec) : Bool :=
  mayWake st h.sender (h.bot.getD "") ms

def fStartNew (h : HailInput) (s : AskReplayState) : Bool :=
  let bot := h.bot.getD ""
  let sid := h.sessionHdr.getD ""
  let runList := (lookupAssoc s.run bot).getD []
  let endList := (lookupAssoc s.ended bot).getD []
  !(runList.any (fun r => r.sid == sid)) && !endList.contains sid

def fStartRoom (h : HailInput) (st : GovBody) (s : AskReplayState) : Bool :=
  let bot := h.bot.getD ""
  let cap := match st.findBot bot with | some b => b.sessions | none => 1
  let runLen := ((lookupAssoc s.run bot).getD []).length
  runLen < cap

def fStartSkills (h : HailInput) (st : GovBody) : Bool :=
  let bot := h.bot.getD ""
  let kindSkills : List String :=
    match st.findBot bot >>= (·.kind) >>= lookupAssoc st.kinds with
    | some ks => ks
    | none => []
  sortBy strLt h.skills == sortBy strLt kindSkills

def fSessionOwn (h : HailInput) : Bool :=
  some h.sender == h.bot && h.session == h.sessionHdr

def fSessionRuns (h : HailInput) (s : AskReplayState) : Bool :=
  let bot := h.bot.getD ""
  let sid := h.sessionHdr.getD ""
  ((lookupAssoc s.run bot).getD []).any (fun r => r.sid == sid)

def fSessionMatter (h : HailInput) (s : AskReplayState) (recordId : String) : Bool :=
  if h.marker == some "END" then true
  else
    let bot := h.bot.getD ""
    let sid := h.sessionHdr.getD ""
    let mVal := thingOf recordId (h.matter.getD "")
    let runs := (lookupAssoc s.run bot).getD []
    if h.marker == some "RELEASE" then
      match runs.find? (fun r => r.sid == sid) with
      | some r => (lookupAssoc r.holds mVal).isSome
      | none => false
    else
      !(runs.any (fun r => r.sid != sid && (lookupAssoc r.holds mVal).isSome))

def fForcedMay (h : HailInput) (st : GovBody) (ms : List MatterRec) : Bool :=
  let bot := h.bot.getD ""
  (st.findBot bot).isSome &&
  (stopsByRole st h.sender bot || (stopGrantsFor st h.sender bot).any (fun g => grantInForce ms g.untilMatter))

def fForcedStop (h : HailInput) (s : AskReplayState) : Bool :=
  let bot := h.bot.getD ""
  let sid := h.sessionHdr.getD ""
  let holds :=
    match ((lookupAssoc s.run bot).getD []).find? (fun r => r.sid == sid) with
    | some r => r.holds.map Prod.fst
    | none => []
  let lift := liftedStops s
  let named := h.re.filter (· != "none")
  let validStops := named.filterMap fun ref =>
    match lookupAssoc s.stops ref, lookupAssoc s.seen ref with
    | some stp, some w =>
      if !lift.contains ref && w.to.contains bot then some stp else none
    | _, _ => none
  if holds.isEmpty then named.isEmpty
  else
    validStops.length == named.length &&
    holds.all (fun m => validStops.any (fun stp => stp.subjects.contains m))

def fUsageBot (h : HailInput) (st : GovBody) : Bool :=
  match h.bot with | some b => (st.findBot b).isSome | none => false

def fUsageSender (h : HailInput) (st : GovBody) (ms : List MatterRec) : Bool :=
  let bot := h.bot.getD ""
  usageMay st h.sender bot || mayWake st h.sender bot ms

def fUsageNames (h : HailInput) (st : GovBody) (s : AskReplayState) : Bool :=
  if h.supersedes.isEmpty then true
  else
    match h.supersedes with
    | [supRef] =>
      match lookupAssoc s.usage supRef with
      | none => false
      | some x =>
        !x.withdrawn && some x.bot == h.bot && some x.session == h.sessionHdr &&
        (x.byWho == h.sender || isOwner st h.sender ||
          (st.kind == .channel &&
            match st.findBot x.bot with | some b => b.answeredBy == h.sender | none => false))
    | _ => false

/-- Check all pre-tie facts of one rule of `pass.asks`. -/
def rulePreTieOk (rule : String) (h : HailInput) (st : GovBody) (ms : List MatterRec)
    (s : AskReplayState) (recordId : String) : Bool :=
  match rule with
  | "decision" => fDecisionNamesAsk h s && fDecisionDecider h st ms s && fDecisionOpen h s && fDecisionFits h s
  | "expire" => fExpireOpen h s && fExpireMay h st s
  | "claim" => fClaimOpen h s && fClaimBy h s
  | "stop" => fStopAct h st && fStopActInForce h st ms
  | "presence" => fPresenceMay h st
  | "withdrawal" => fWithdrawsOwn h s
  | "take-up" => fTakeUpOpen h s && fTakeUpScope h st ms s
  | "start" => fStartBot h st && fStartMay h st ms && fStartNew h s && fStartRoom h st s && fStartSkills h st
  | "session" => fSessionOwn h && fSessionRuns h s && fSessionMatter h s recordId
  | "forced-end" => fForcedMay h st ms && fSessionRuns h s && fForcedStop h s
  | "usage" => fUsageBot h st && fUsageSender h st ms && fUsageNames h st s
  | _ => true

/-- `define.close-tie`: contested `(rule, Kernel4.CloseThing)` list for a plain-valid hail. -/
def thingsOf (h : HailInput) (s : AskReplayState) (recordId : String) : List (String × Kernel4.CloseThing) :=
  let target := match h.re with | [r] => r | _ => ""
  let t1 : List (String × Kernel4.CloseThing) :=
    if h.marker == some "DECISION" then [("decision", .ask target)]
    else if h.marker == some "EXPIRE" then
      let ofAsk : Option String :=
        if (lookupAssoc s.asks target).isSome then some target
        else (lookupAssoc s.decs target).map (·.ask)
      match ofAsk with
      | some a => [("expire", .ask a)]
      | none => [("expire", .hail target)]
    else if h.marker == some "WILCO" then
      match lookupAssoc s.decs target with
      | some d => if d.scope == "once" then [("claim", .ask d.ask)] else []
      | none => []
    else if h.marker == some "AWAY" || h.marker == some "BACK" then
      [("presence", .principal (h.marker.getD ""))]
    else []
  let bot := h.bot.getD ""
  let sid := h.sessionHdr.getD ""
  let t2 : List (String × Kernel4.CloseThing) :=
    if h.marker == some "START" then [("start", .room bot)]
    else if h.marker == some "END" then [("session", .session bot sid "end")]
    else if h.marker == some "FORCED END" then [("forced-end", .session bot sid "end")]
    else if h.marker == some "CLAIM" || h.marker == some "RELEASE" then
      [("session", .session bot sid "use"),
       ("session", .held bot (thingOf recordId (h.matter.getD "")))]
    else if h.marker == some "USAGE" then
      let c1 := match h.usageBody with
        | some ub => if ub.mode == "cumulative" then [("usage", .count bot sid)] else []
        | none => []
      let c2 := match h.supersedes with
        | supRef :: _ => [("usage", .checkpoint supRef)]
        | [] => []
      c1 ++ c2
    else []
  let t3 : List (String × Kernel4.CloseThing) :=
    match h.takeUp, h.handBack with
    | some tu, _ => [("take-up", .ask tu)]
    | none, some hb => [("take-up", .ask hb)]
    | none, none => []
  let t4 : List (String × Kernel4.CloseThing) :=
    if hailWithdraws h then
      let supRef := h.supersedes.headD ""
      if (lookupAssoc s.asks supRef).isSome then [("withdrawal", .ask supRef)]
      else [("withdrawal", .hail supRef)]
    else []
  t1 ++ t2 ++ t3 ++ t4

/-- `define.close-tie`: first rival index in the same turn using `Kernel4.clash`. -/
def closeRival (tinfo : List (Nat × List (String × Kernel4.CloseThing))) (rule : String) (atIdx : Nat) :
    Option Nat :=
  let mine := ((lookupNat tinfo atIdx).getD []).filterMap fun (r, th) => if r == rule then some th else none
  let sorted := sortBy (fun a b => a.1 < b.1) tinfo
  (sorted.find? fun (y, others) =>
    y != atIdx && mine.any (fun m => others.any (fun (_, o) => Kernel4.clash m o))).map Prod.fst

/-- Judge one rule of `pass.asks`, returning `none` if all facts hold or `some (code, fact, byIdx)`. -/
def judgeAskRule (tinfo : List (Nat × List (String × Kernel4.CloseThing))) (rule : String)
    (lh : LandedHail) (st : GovBody) (ms : List MatterRec) (s : AskReplayState) (recordId : String) :
    Option (String × String × Option Nat) :=
  let h := lh.input
  match rule with
  | "decision" =>
    if !fDecisionNamesAsk h s then some ("h-decision-ask", "decision-names-ask", none)
    else if !fDecisionDecider h st ms s then some ("h-decider", "decision-decider", none)
    else if !fDecisionOpen h s then some ("h-decision-closed", "decision-open", none)
    else if !fDecisionFits h s then some ("h-decision-fit", "decision-fits", none)
    else match closeRival tinfo "decision" lh.atIdx with
      | some r => some ("h-close-tie", "decision-no-tie", some r)
      | none => none
  | "expire" =>
    if !fExpireOpen h s then some ("h-expire-closed", "expire-open", none)
    else if !fExpireMay h st s then some ("h-expire", "expire-may", none)
    else match closeRival tinfo "expire" lh.atIdx with
      | some r => some ("h-close-tie", "expire-no-tie", some r)
      | none => none
  | "claim" =>
    if !fClaimOpen h s then some ("h-claim-spent", "claim-open", none)
    else if !fClaimBy h s then some ("h-claim", "claim-by", none)
    else match closeRival tinfo "claim" lh.atIdx with
      | some r => some ("h-close-tie", "claim-no-tie", some r)
      | none => none
  | "stop" =>
    if !fStopAct h st then some ("h-stop", "stop-act", none)
    else if !fStopActInForce h st ms then some ("h-grant-ended", "stop-act-in-force", none)
    else none
  | "presence" =>
    if !fPresenceMay h st then some ("h-presence", "presence-may", none)
    else match closeRival tinfo "presence" lh.atIdx with
      | some r => some ("h-close-tie", "presence-no-tie", some r)
      | none => none
  | "withdrawal" =>
    if !fWithdrawsOwn h s then some ("h-withdrawal", "withdraws-own", none)
    else match closeRival tinfo "withdrawal" lh.atIdx with
      | some r => some ("h-close-tie", "withdrawal-no-tie", some r)
      | none => none
  | "take-up" =>
    if !fTakeUpOpen h s then some ("h-take-up-closed", "take-up-open", none)
    else if !fTakeUpScope h st ms s then some ("h-take-up", "take-up-scope", none)
    else match closeRival tinfo "take-up" lh.atIdx with
      | some r => some ("h-close-tie", "take-up-no-tie", some r)
      | none => none
  | "start" =>
    if !fStartBot h st then some ("h-session-bot", "start-bot", none)
    else if !fStartMay h st ms then some ("h-wake", "start-may", none)
    else if !fStartNew h s then some ("h-session-reused", "start-new", none)
    else if !fStartRoom h st s then some ("h-session-cap", "start-room", none)
    else if !fStartSkills h st then some ("h-start-skills", "start-skills", none)
    else match closeRival tinfo "start" lh.atIdx with
      | some r => some ("h-session-tie", "start-no-tie", some r)
      | none => none
  | "session" =>
    if !fSessionOwn h then some ("h-session-sender", "session-own", none)
    else if !fSessionRuns h s then some ("h-session-ended", "session-runs", none)
    else if !fSessionMatter h s recordId then some ("h-session-matter", "session-matter", none)
    else match closeRival tinfo "session" lh.atIdx with
      | some r => some ("h-session-tie", "session-no-tie", some r)
      | none => none
  | "forced-end" =>
    if !fForcedMay h st ms then some ("h-forced-end", "forced-may", none)
    else if !fSessionRuns h s then some ("h-session-ended", "forced-runs", none)
    else if !fForcedStop h s then some ("h-forced-stop", "forced-stop", none)
    else match closeRival tinfo "forced-end" lh.atIdx with
      | some r => some ("h-session-tie", "forced-no-tie", some r)
      | none => none
  | "usage" =>
    if !fUsageBot h st then some ("h-session-bot", "usage-bot", none)
    else if !fUsageSender h st ms then some ("h-usage", "usage-sender", none)
    else if !fUsageNames h st s then some ("h-usage-withdrawal", "usage-names", none)
    else match closeRival tinfo "usage" lh.atIdx with
      | some r => some ("h-session-tie", "usage-no-tie", some r)
      | none => none
  | _ => none

/-- `define.holds`: evaluate a single `holds` query at the end of the record. -/
def evalHolds (headDoc : GovBody) (asksEnd : AskReplayState) (matters : List MatterRec)
    (q : HoldsQuery) : Bool :=
  let isPers := isPersonAddr q.who
  let (entryFound, grants, hasGrantsKey, persRole) :=
    if isPers then
      match headDoc.findPerson (personNameOf q.who) with
      | some p => (true, p.grants, true, p.role)
      | none => (false, [], false, none)
    else
      match headDoc.findBot q.who with
      | some b => (true, b.grants, b.hasGrantsKey, none)
      | none => (false, [], false, none)
  if !entryFound then false
  else
    let toBot := (headDoc.findBot q.to).isSome
    let toPers := isPersonAddr q.to && (headDoc.findPerson (personNameOf q.to)).isSome
    let owner := isOwner headDoc q.who
    let listedTo := toBot || toPers
    let orgTeam := headDoc.teams.find? (fun t => t.isOrg)
    let granted (fits : GrantEntry → Bool) : Bool :=
      grants.any fun g =>
        g.act == q.act && toBot && grantReaches g q.to && fits g && grantInForce matters g.untilMatter
    let readMarker (m : Option String) : String :=
      let s := m.getD "INFORMATION"
      if s == "INFORMATION" || s == "ADVICE" || s == "WARNING" || s == "QUESTION" ||
         s == "ANSWER" || s == "REQUEST" || s == "RECEIVED" || s == "WILCO" ||
         s == "DONE" || s == "DECLINED" || s == "DECISION" || s == "EXPIRE" ||
         s == "STOP" || s == "AWAY" || s == "BACK" || s == "START" || s == "END" ||
         s == "CLAIM" || s == "RELEASE" || s == "FORCED END" || s == "USAGE" ||
         s == "GOVERNANCE" || s == "SELF-GOVERNANCE" || s == "PROFILE" ||
         s == "REDACTION" || s == "VERDICT" || s == "MERGE" || s == "DISCLOSURE" then s
      else "INFORMATION"
    if q.act == "bot.wake" then mayWake headDoc q.who q.to matters
    else if q.act == "hail.owner" then
      if q.to != "owner" then false
      else if owner || (headDoc.kind == .personal && !isPers) || (isPers && persRole == some "member") then true
      else
        match headDoc.findTeam (teamPrefixOf q.who) with
        | some team =>
          if team.principal == some q.who && (team.isOrg || team.isAudit) then true
          else !isPers && team.lead == some q.who && (orgTeam.isNone || asksEnd.away)
        | none => false
    else if q.act == "hail.stop" then
      toBot && (stopsByRole headDoc q.who q.to || granted (fun _ => true))
    else if q.act == "hail.brief" then
      toBot && (owner || granted (fun _ => true))
    else
      let openChannel := headDoc.kind == .channel && (isPers || !hasGrantsKey) && listedTo
      if q.act == "hail.warn" then
        if openChannel || (listedTo && (owner || (isPers && toPers))) then true
        else
          let myHome := teamPrefixOf q.who
          let sameTeam := !isPers && toBot && myHome == teamPrefixOf q.to && (headDoc.findTeam myHome).isSome
          sameTeam || granted (fun _ => true)
      else if q.act == "hail.message" then
        let mk := readMarker q.marker
        if mk != "INFORMATION" && mk != "ADVICE" && mk != "QUESTION" && mk != "REQUEST" then false
        else if listedTo && (owner || openChannel || (isPers && toPers)) then true
        else if isPers && headDoc.kind == .org && (match orgTeam with | some ot => ot.principal == some q.to | none => false) then true
        else granted (fun g => match g.only with | none => true | some ks => ks.contains mk)
      else if q.act == "hail.answer" then
        if listedTo && (owner || openChannel || (isPers && toPers)) then true
        else
          let answersPerson :=
            match q.re >>= lookupAssoc asksEnd.seen with
            | some asked => !isPers && toPers && asked.sender == q.to && asked.to.contains q.who
            | none => false
          if answersPerson then true
          else granted (fun _ => true)
      else false

/-- `define.usage-adds`: project non-withdrawn usage checkpoints using `Kernel4.usageDelta`. -/
def projectUsage (landed : Array LandedHail) (turns : Array Nat) (s : AskReplayState) : List UsageRow :=
  let live := s.usage.filterMap fun (_, u) => if u.withdrawn then none else some u
  -- Distinct modes per `(bot, session)`
  let modesMap : List (String × List String) :=
    live.foldl (fun acc u =>
      let k := u.bot ++ "\x00" ++ u.session
      let cur := (lookupAssoc acc k).getD []
      let cur' := if cur.contains u.body.mode then cur else cur ++ [u.body.mode]
      upsertStr acc k cur') []
  let ordered := sortBy (fun a b =>
    let ca := (landed[a.atIdx]?).map (·.commitIdx) |>.getD 0
    let cb := (landed[b.atIdx]?).map (·.commitIdx) |>.getD 0
    let ta := turns.getD a.atIdx 0
    let tb := turns.getD b.atIdx 0
    if ca != cb then ca < cb else if ta != tb then ta < tb else a.atIdx < b.atIdx) live
  let (rowsByIdx, _) :=
    ordered.foldl (fun (accRows, beforeMap) u =>
      let k := u.bot ++ "\x00" ++ u.session
      let isCum := u.body.mode == "cumulative"
      let sortedModels := sortBy (fun a b => strLt a.1 b.1) u.body.models
      let (addsRev, resetHit, beforeMap') :=
        sortedModels.foldl (fun (mAcc, rHit, bMap) (mName, ctrs) =>
          let sortedCtrs := sortBy (fun a b => strLt a.1 b.1) ctrs
          let (cAccRev, rHit', bMap') :=
            sortedCtrs.foldl (fun (cAcc, rH, bm) (cName, nowVal) =>
              let ck := k ++ "\x00" ++ mName ++ "\x00" ++ cName
              let wasVal := if isCum then (lookupAssoc bm ck).getD 0 else 0
              let (added, didReset) := Kernel4.usageDelta isCum wasVal nowVal
              let bm' := if isCum then upsertStr bm ck nowVal else bm
              ((cName, added) :: cAcc, rH || didReset, bm')) ([], rHit, bMap)
          ((mName, cAccRev.reverse) :: mAcc, rHit', bMap')) ([], false, beforeMap)
      let hasMix := ((lookupAssoc modesMap k).getD []).length > 1
      let marks := (if hasMix then ["mode-mix"] else []) ++ (if resetHit then ["counter-reset"] else [])
      let row : UsageRow :=
        { id := u.id, sha256 := u.sha256, bot := u.bot, session := u.session, byWho := u.byWho,
          mode := u.body.mode, matter := u.matter, re := u.re,
          atTime := u.body.windowEnd.getD u.atTime, adds := addsRev.reverse, marks := marks }
      ((u.atIdx, row) :: accRows, beforeMap')) ([], [])
  (sortBy (fun a b => a.1 < b.1) rowsByIdx).map Prod.snd

-- ============================================================================
-- 11. Top-Level Replay Entry Point (`define.replay-result`)
-- ============================================================================

def replay (rec : RecordInput) : ReplayOutput :=
  if !rec.complete then
    .halt "h-record-incomplete" "whole-chain"
  else
    let landed := landRecord rec.commits
    let n := landed.size
    let place := buildPlace landed
    match landed[0]? with
    | none => .halt "h-genesis" "genesis-form"
    | some first =>
      match first.input.verdict with
      | .notJudged cause => .halt cause "first-not-judged"
      | .fault _ => .halt "h-genesis" "genesis-form"
      | .pass =>
        match first.input.govBody with
        | none => .halt "h-genesis" "genesis-form"
        | some d =>
          let isGov := first.input.marker == some "GOVERNANCE"
          let headersOk := first.input.re == ["none"] && first.input.after == ["none"] && first.input.supersedes.isEmpty
          let senderOk :=
            if d.hasRootKeys then first.input.sender == d.rootHolder.getD ""
            else isOwnerOrHost d first.input.sender
          if !(isGov && headersOk && senderOk) then
            .halt "h-genesis" "genesis-form"
          else if d.hasRootKeys && !(d.rootKeys.all (fun rk => first.input.proves rk.fullKey)) then
            .halt "h-genesis" "genesis-signed"
          else if (match rec.pin with | some p => p.recordId != first.input.sha256 | none => false) then
            .halt "h-record-pin" "pin"
          else if d.hasRootKeys && !pinRootsOk rec.pin d.rootKeys then
            .halt "h-record-pin" "pin"
          else
            -- ---- Pass 1: Governance ----
            let stopIdx := findStopIdx landed
            let initRes0 : List (Nat × (String × Option String × Option String × Option Nat)) :=
              [(0, ("stands", none, none, none))]
            let initRes :=
              landed.toList.foldl (fun acc lh =>
                if lh.spent && lh.atIdx < stopIdx then
                  upsertNat acc lh.atIdx ("void", some "h-id-duplicate-path", some "lands-once", none)
                else acc) initRes0
            let initGov : GovPassState :=
              { head := first
                headDoc := d
                standing := [(first, d)]
                rootHistory := d.rootKeys.map (·.keyId)
                hadCover := coveredIn d
                before := []
                judgedGov := []
                results := initRes
                halted := none }
            let govSt := runGovLoop landed place stopIdx rec.pin initGov
            match govSt.halted with
            | some (code, fact) => .halt code fact
            | none =>
              let stopCode := match landed[stopIdx]? with | some sh => ownReadingCode sh.input.verdict | none => none
              let resAfterGov :=
                (List.range (n - stopIdx)).foldl (fun acc off =>
                  let x := stopIdx + off
                  match landed[x]? with
                  | some lh =>
                    if lh.input.marker == some "GOVERNANCE" || lh.input.marker == some "SELF-GOVERNANCE" || x == stopIdx then
                      upsertNat acc x ("not-judged", stopCode, some "later-version", none)
                    else acc
                  | none => acc) govSt.results
              -- ---- Pass 2: Self-Governance ----
              let selfSt := runSelfPass landed place stopIdx govSt.standing govSt.before resAfterGov
              let finalFallen := computeFalls landed place govSt.standing selfSt.stood (n + 1)
              let resAfterSelf :=
                finalFallen.foldl (fun acc (atIdx, (why, byIdx)) =>
                  upsertNat acc atIdx ("void", some why, some "falls", some byIdx)) selfSt.results
              let finalOwnList : List (String × LandedHail) :=
                selfSt.stood.foldl (fun acc s =>
                  if (lookupNat finalFallen s.lh.atIdx).isNone then
                    upsertStr acc s.lh.input.sender s.lh
                  else acc) []
              let finalOwnBodyMap : List (String × SelfBody) :=
                selfSt.stood.foldl (fun acc s =>
                  if (lookupNat finalFallen s.lh.atIdx).isNone then
                    upsertStr acc s.lh.input.sender s.body
                  else acc) []
              -- ---- Pass 3: Ordinary Hails (cover & cover-falls) ----
              let (resAfterCover, landedPlainRev) :=
                (List.range (n - 1)).foldl (fun (accRes, accPlain) off =>
                  let x := off + 1
                  match landed[x]? with
                  | none => (accRes, accPlain)
                  | some lh =>
                    if lh.input.marker == some "GOVERNANCE" || lh.input.marker == some "SELF-GOVERNANCE" ||
                       (lookupNat accRes x).isSome then
                      (accRes, accPlain)
                    else if x > stopIdx then
                      (upsertNat accRes x ("not-judged", stopCode, some "later-version", none), accPlain)
                    else if lh.input.verdict != .pass then
                      let tag := if isNotJudged lh.input.verdict then "not-judged" else "void"
                      (upsertNat accRes x (tag, ownReadingCode lh.input.verdict, some "own-reading", none), accPlain)
                    else
                      match lookupNat govSt.before x with
                      | none => (accRes, accPlain)
                      | some (_, stDoc) =>
                        let curOwn := ownAt landed place govSt.standing selfSt.stood lh.input.sender x
                        match judgeCover lh.input stDoc (curOwn.map (·.body)) with
                        | some (code, fact) =>
                          (upsertNat accRes x ("void", some code, some fact, none), accPlain)
                        | none =>
                          let (whoOpt, cntKeys) :=
                            if needsSig lh.input stDoc then
                              countingKeys lh.input stDoc (curOwn.map (·.body))
                            else (none, [])
                          let lp : LandedPlain :=
                            { atIdx := x, ownAtLanding := curOwn, signerWho := whoOpt, counting := cntKeys }
                          (upsertNat accRes x ("stands", none, none, none), lp :: accPlain)) (resAfterSelf, [])
              let landedPlain := landedPlainRev.reverse
              let (resAfterFalls, coverMap0, fellAtMap) :=
                landedPlain.foldl (fun (accRes, accCov, accFell) lp =>
                  match evalCoverFalls landed place govSt.standing selfSt.stood govSt.before lp with
                  | .ok cinfo => (accRes, upsertNat accCov lp.atIdx cinfo, accFell)
                  | .error (fAt, byIdx) =>
                    (upsertNat accRes lp.atIdx ("void", some "h-key-revoked", some "cover-falls", byIdx),
                     accCov,
                     upsertNat accFell lp.atIdx fAt)) (resAfterCover, [], [])
              -- ---- Pass 4: Matters ----
              let recordId := first.input.sha256
              let (resAfterMatter, coverAfterMatter, countsFinal) :=
                landedPlain.foldl (fun (accRes, accCov, accCnt) lp =>
                  match landed[lp.atIdx]?, lookupNat govSt.before lp.atIdx with
                  | some lh, some (_, stDoc) =>
                    let msHere := mattersAt landed govSt.before accCnt fellAtMap recordId lp.atIdx
                    match judgeMatter lh.input stDoc msHere recordId with
                    | some (code, fact) =>
                      (upsertNat accRes lp.atIdx ("void", some code, some fact, none),
                       removeNat accCov lp.atIdx,
                       accCnt ++ [(lp.atIdx, false)])
                    | none =>
                      (accRes, accCov, accCnt ++ [(lp.atIdx, true)])
                  | _, _ => (accRes, accCov, accCnt)) (resAfterFalls, coverMap0, [])
              let finalMatters := mattersAt landed govSt.before countsFinal fellAtMap recordId n
              -- ---- Pass 5: Asks, Decisions, Stops, Presence, Sessions & Usage ----
              let turns := computeTurns landed place
              let apass : List Nat := countsFinal.filterMap (fun (idx, ok) => if ok then some idx else none)
              let rawTurns : List (Nat × Nat) :=
                apass.foldl (fun acc x =>
                  let ct := ((landed[x]?).map (·.commitIdx) |>.getD 0, turns.getD x 0)
                  if acc.contains ct then acc else acc ++ [ct]) []
              let sortedTurns := sortBy (fun a b => Kernel4.turnBefore a b) rawTurns
              let (resFinal, coverFinal, acountsFinal, judgedByFinal) :=
                sortedTurns.foldl (fun (accRes, accCov, accAcnt, accJby) ct =>
                  let xs := apass.filter fun x =>
                    ((landed[x]?).map (·.commitIdx) |>.getD 0, turns.getD x 0) == ct
                  -- Phase 1 of turn: snapshot context, rules, and pre-tie-valid contested things
                  let ctxList : List (Nat × (GovBody × List MatterRec × AskReplayState × List String)) :=
                    xs.filterMap fun x =>
                      match landed[x]? with
                      | none => none
                      | some lh =>
                        let stDoc := (stateFound landed turns govSt.standing (first, d) x).2
                        let msHere := mattersFound landed turns govSt.before countsFinal fellAtMap recordId x
                        let asHere := asksAt landed turns govSt.standing (first, d) accAcnt fellAtMap recordId x
                        let rules := askRulesFor lh.input asHere
                        some (x, (stDoc, msHere, asHere, rules))
                  let tinfo : List (Nat × List (String × Kernel4.CloseThing)) :=
                    ctxList.filterMap fun (x, (stDoc, msHere, asHere, rules)) =>
                      match landed[x]? with
                      | none => none
                      | some lh =>
                        let isPlain := rules.all (fun r => rulePreTieOk r lh.input stDoc msHere asHere recordId)
                        let ths := if isPlain then thingsOf lh.input asHere recordId else []
                        some (x, ths)
                  -- Phase 2 of turn: judge each hail against its rules in order
                  ctxList.foldl (fun (rA, cA, acA, jbA) (x, (stDoc, msHere, asHere, rules)) =>
                    match landed[x]? with
                    | none => (rA, cA, acA, jbA)
                    | some lh =>
                      let found := rules.foldl (fun cur rule =>
                        match cur with
                        | some _ => cur
                        | none => judgeAskRule tinfo rule lh stDoc msHere asHere recordId) none
                      let jbA' := upsertNat jbA x rules
                      match found with
                      | some (code, fact, byIdx) =>
                        (upsertNat rA x ("void", some code, some fact, byIdx),
                         removeNat cA x,
                         acA ++ [(x, false)],
                         jbA')
                      | none =>
                        (rA, cA, acA ++ [(x, true)], jbA')) (accRes, accCov, accAcnt, accJby))
                  (resAfterMatter, coverAfterMatter, [], [])
              let asksEnd := asksAt landed turns govSt.standing (first, d) acountsFinal fellAtMap recordId n
              -- ---- Project Output (`define.replay-result`) ----
              let hailRows : List HailResultRow :=
                landed.toList.filterMap fun lh =>
                  match lookupNat resFinal lh.atIdx with
                  | none => none
                  | some (resTag, code, fact, byIdx) =>
                    let byId := byIdx.bind fun idx => (landed[idx]?).bind (·.input.readableId)
                    let (covKind, covSigner, covKeys) :=
                      match lookupNat coverFinal lh.atIdx with
                      | some ci => (some ci.kind, ci.signer, some ci.keys)
                      | none => (none, none, none)
                    let idStr := lh.input.readableId.getD ""
                    let pathOpt := if lh.input.readableId.isSome then none else some lh.input.path
                    let jRules := (lookupNat judgedByFinal lh.atIdx).getD []
                    some {
                      id := idStr
                      path := pathOpt
                      sha256 := lh.input.sha256
                      marker := lh.input.marker
                      result := resTag
                      code := code
                      fact := fact
                      byId := byId
                      cover := covKind
                      signer := covSigner
                      keys := covKeys
                      rules := jRules
                    }
              let headDoc := govSt.headDoc
              let ownOut : List (String × String) :=
                (sortBy (fun a b => strLt a.1 b.1) finalOwnList).filterMap fun (who, lh) =>
                  let pname := personNameOf who
                  if (headDoc.findPerson pname).isSome then
                    some (pname, lh.input.readableId.getD "")
                  else none
              let keysRaw : List ActiveKeyRow :=
                (allListedSenders headDoc).foldl (fun acc holder =>
                  let act := activeKeys holder headDoc (lookupAssoc finalOwnBodyMap holder)
                  let rows := act.map fun (_, (ns, kv)) =>
                    { holder := holder
                      publicKey := kv.text
                      namespaces := (allNamespaces.filter (fun n => ns.contains n)).map nsToStr }
                  acc ++ rows) []
              let keysOut := sortBy (fun a b =>
                if a.holder == b.holder then strLt a.publicKey b.publicKey
                else strLt a.holder b.holder) keysRaw
              let mattersOut : List MatterRow :=
                finalMatters.map fun m =>
                  { id := m.id
                    sha256 := m.sha256
                    name := m.name
                    title := m.title
                    team := m.team
                    parent := m.parent
                    serves := m.serves
                    tags := m.tags
                    status := m.status }
              let placeOf (ref : String) : Nat := (lookupAssoc place ref).getD 0
              let asksSorted := sortBy (fun a b => placeOf a.1 < placeOf b.1) asksEnd.asks
              let asksOut : List AskRow :=
                asksSorted.map fun (_, x) =>
                  let decOpt := x.decision >>= lookupAssoc asksEnd.decs
                  { id := x.id, sha256 := x.sha256, state := x.state, decision := x.decision,
                    claim := decOpt.bind (·.claim), lapsed := (decOpt.map (·.lapsed)).getD false,
                    taker := x.taker }
              let liftEnd := liftedStops asksEnd
              let stopsSorted := sortBy (fun a b => placeOf a.1 < placeOf b.1)
                (asksEnd.stops.filter (fun p => !liftEnd.contains p.1))
              let stopsOut : List StopRow :=
                stopsSorted.map fun (_, stp) => { id := stp.id, sha256 := stp.sha256 }
              let seenSorted := sortBy (fun a b => placeOf a.1 < placeOf b.1) asksEnd.seen
              let owedOut : List OwedRow :=
                seenSorted.foldl (fun acc (ref, _) =>
                  let aOpt := lookupAssoc asksEnd.asks ref
                  let skipAsk := match aOpt with | some a => a.state != "open" | none => false
                  let skipStop := (lookupAssoc asksEnd.stops ref).isSome && liftEnd.contains ref
                  if skipAsk || skipStop then acc
                  else
                    let dRows : List OwedRow :=
                      match lookupAssoc asksEnd.owed ref with
                      | none => []
                      | some oe =>
                        oe.debts.foldl (fun rAcc (who, whats) =>
                          rAcc ++ whats.map (fun w => { id := oe.id, sha256 := oe.sha256, byWho := who, what := w })) []
                    let aRows : List OwedRow :=
                      match aOpt with
                      | none => []
                      | some x =>
                        let byOpt : Option String :=
                          if headDoc.kind != .channel then some "owner"
                          else
                            match headDoc.findBot x.sender with
                            | some b => if b.answeredBy == x.to then some x.to else none
                            | none => none
                        match byOpt with
                        | some byW => [{ id := x.id, sha256 := x.sha256, byWho := byW, what := "decision" }]
                        | none => []
                    acc ++ dRows ++ aRows) []
              let sessionsRaw : List (Nat × SessionRow) :=
                asksEnd.run.foldl (fun acc (bot, rs) =>
                  acc ++ rs.map fun r =>
                    let holdsSorted := (sortBy (fun a b => a.2 < b.2) r.holds).map Prod.fst
                    (r.atIdx, { bot := bot, session := r.sid, id := r.id, sha256 := r.sha256, holds := holdsSorted })) []
              let sessionsOut : List SessionRow :=
                (sortBy (fun a b => a.1 < b.1) sessionsRaw).map Prod.snd
              let usageOut : List UsageRow := projectUsage landed turns asksEnd
              let holdsResults : List Bool :=
                rec.holdsQueries.map (evalHolds headDoc asksEnd finalMatters)
              .read recordId (govSt.head.input.readableId.getD "") hailRows ownOut keysOut mattersOut
                    asksOut stopsOut asksEnd.away owedOut sessionsOut usageOut holdsResults

-- ============================================================================
-- 12. JSON Deserialization & Serialization
-- ============================================================================

def parseNamespace : String → Except String Namespace
  | "hail" => .ok .hail
  | "hail-decision" => .ok .hailDecision
  | "hail-governance" => .ok .hailGovernance
  | s => .error s!"unknown namespace '{s}'"

def parseRecordKind : String → Except String RecordKind
  | "personal" => .ok .personal
  | "org" => .ok .org
  | "channel" => .ok .channel
  | s => .error s!"unknown record kind '{s}'"

def parseSigningMode : String → Except String SigningMode
  | "optional" => .ok .optional
  | "enforced" => .ok .enforced
  | s => .error s!"unknown signing mode '{s}'"

def parseKeyVal (j : Json) : Except String KeyVal := do
  let text ← getStr j "text"
  let keyId ← getStr j "key_id"
  let fullKey ← getStr j "full_key"
  .ok { text := text, keyId := keyId, fullKey := fullKey }

def parseKeyWithNs (j : Json) : Except String KeyWithNs := do
  let key ← parseKeyVal j
  let nsStrs ← getStrList j "namespaces"
  let nss ← nsStrs.mapM parseNamespace
  .ok { key := key, namespaces := nss }

def parseGrantEntry (j : Json) : Except String GrantEntry := do
  let act ← getStr j "act"
  let inTeams ← getOptStrList j "in"
  let untilM ← getOptStr j "until"
  let toPats ← getStrList j "to"
  let only ← getOptStrList j "only"
  let kinds ← getOptStrList j "kinds"
  .ok { act := act, inTeams := inTeams, untilMatter := untilM,
        toPatterns := toPats, only := only, kinds := kinds }

def parsePersonEntry (j : Json) : Except String PersonEntry := do
  let name ← getStr j "name"
  let role ← getOptStr j "role"
  let standing ← getOptStr j "standing"
  let teams ← getStrList j "teams"
  let matters ← getOptStrList j "matters"
  let firstKey ←
    match getField j "first_key" with
    | none | some .null => .ok none
    | some fk => do .ok (some (← parseKeyWithNs fk))
  let grants ←
    match getField j "grants" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseGrantEntry
    | _ => .error "person.grants must be array"
  let seenBy ← getStrList j "seen_by"
  .ok { name := name, role := role, standing := standing, teams := teams,
        matters := matters, firstKey := firstKey, grants := grants, seenBy := seenBy }

def parseBotEntry (j : Json) : Except String BotEntry := do
  let addr ← getStr j "addr"
  let answeredBy ← getStr j "answered_by"
  let signingKey ←
    match getField j "signing_key" with
    | none | some .null => .ok none
    | some sk => do .ok (some (← parseKeyWithNs sk))
  let grants ←
    match getField j "grants" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseGrantEntry
    | _ => .error "bot.grants must be array"
  let kind ← getOptStr j "kind"
  let sessions : Nat :=
    match getField j "sessions" with
    | some (.num n) => n.toNat
    | _ => 1
  let hasGrantsKey ← getBool j "has_grants_key" false
  .ok { addr := addr, answeredBy := answeredBy, signingKey := signingKey, grants := grants,
        kind := kind, sessions := sessions, hasGrantsKey := hasGrantsKey }

def parseTeamEntry (j : Json) : Except String TeamEntry := do
  let name ← getStr j "name"
  let filers ← getStrList j "filers"
  let principal ← getOptStr j "principal"
  let isAudit ← getBool j "audit" false
  let lead ← getOptStr j "lead"
  let isOrg ← getBool j "org" false
  .ok { name := name, filers := filers, principal := principal, isAudit := isAudit,
        lead := lead, isOrg := isOrg }

def parseRetiredKeyEntry (j : Json) : Except String RetiredKeyEntry := do
  let name ← getStr j "name"
  let keyId ← getStr j "key_id"
  let holder ← getOptStr j "holder"
  let raw := (getField j "raw").getD .null
  .ok { name := name, keyId := keyId, holder := holder, raw := raw }

def parseRevokedKeyEntry (j : Json) : Except String RevokedKeyEntry := do
  let name ← getStr j "name"
  let keyId ← getStr j "key_id"
  let holder ← getOptStr j "holder"
  let cuts ← getStrList j "cuts"
  let raw := (getField j "raw").getD .null
  .ok { name := name, keyId := keyId, holder := holder, cuts := cuts, raw := raw }

def parseJsonTable (j : Json) (field : String) : Except String (List (String × Json)) :=
  match getField j field with
  | none | some .null => .ok []
  | some (.obj kvs) => .ok kvs
  | _ => .error s!"field '{field}' must be object"

def parseKindEntry (j : Json) : Except String (String × List String) := do
  let name ← getStr j "name"
  let skills ← getStrList j "skills"
  .ok (name, skills)

def parseGovBody (j : Json) : Except String GovBody := do
  let kind ← parseRecordKind (← getStr j "kind")
  let signing ← parseSigningMode (← getStr j "signing")
  let hasRootKeys ← getBool j "has_root_keys" false
  let rootHolder ← getOptStr j "root_holder"
  let rootKeys ←
    match getField j "root_keys" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseKeyVal
    | _ => .error "gov.root_keys must be array"
  let people ←
    match getField j "people" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parsePersonEntry
    | _ => .error "gov.people must be array"
  let bots ←
    match getField j "bots" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseBotEntry
    | _ => .error "gov.bots must be array"
  let teams ←
    match getField j "teams" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseTeamEntry
    | _ => .error "gov.teams must be array"
  let retiredPeople ← parseJsonTable j "retired_people"
  let retiredIdentities ← parseJsonTable j "retired_identities"
  let retiredKeys ←
    match getField j "retired_keys" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseRetiredKeyEntry
    | _ => .error "gov.retired_keys must be array"
  let revokedKeys ←
    match getField j "revoked_keys" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseRevokedKeyEntry
    | _ => .error "gov.revoked_keys must be array"
  let kinds ←
    match getField j "kinds" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseKindEntry
    | _ => .error "gov.kinds must be array"
  .ok { kind := kind, signing := signing, hasRootKeys := hasRootKeys, rootHolder := rootHolder,
        rootKeys := rootKeys, people := people, bots := bots, teams := teams,
        retiredPeople := retiredPeople, retiredIdentities := retiredIdentities,
        retiredKeys := retiredKeys, revokedKeys := revokedKeys, kinds := kinds }

def parseSelfBody (j : Json) : Except String SelfBody := do
  let hasKeys ← getBool j "has_keys_table" false
  let hasRet ← getBool j "has_retired_keys_table" false
  let keys ←
    match getField j "keys" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseKeyWithNs
    | _ => .error "self.keys must be array"
  let retiredKeys ←
    match getField j "retired_keys" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseRetiredKeyEntry
    | _ => .error "self.retired_keys must be array"
  let intervals ← getStrList j "intervals"
  .ok { hasKeysTable := hasKeys, hasRetiredKeysTable := hasRet,
        keys := keys, retiredKeys := retiredKeys, intervals := intervals }

def parseUsageBody (j : Json) : Except String UsageBody := do
  let mode ← getStr j "mode"
  let windowEnd ← getOptStr j "window_end"
  let models ←
    match getField j "models" with
    | none | some .null => .ok []
    | some (.obj mkvs) =>
      mkvs.mapM fun (mName, mVal) =>
        match mVal with
        | .obj ckvs => do
          let ctrs ← ckvs.mapM fun (cName, cVal) =>
            match cVal with
            | .num n => .ok (cName, n.toNat)
            | _ => .error s!"usage counter '{cName}' must be integer"
          .ok (mName, ctrs)
        | _ => .error s!"usage model '{mName}' must be object"
    | _ => .error "usage.models must be object"
  .ok { mode := mode, windowEnd := windowEnd, models := models }

def parseVerifiedBlock (j : Json) : Except String VerifiedBlock := do
  let fk ← getStr j "full_key"
  let ns ← getStr j "namespace"
  .ok { fullKey := fk, ns := ns }

def parseHailInput (j : Json) : Except String HailInput := do
  let path ← getStr j "path"
  let sha ← getStr j "sha256"
  let vStr ← getStr j "verdict"
  let vCode ← getOptStr j "code"
  let verdict ←
    match vStr with
    | "pass" => .ok OwnReading.pass
    | "refuse" => .ok (OwnReading.fault (vCode.getD ""))
    | "not-judged" => .ok (OwnReading.notJudged (vCode.getD ""))
    | _ => .error s!"unknown verdict '{vStr}'"
  let rid ← getOptStr j "id"
  let readableId := match rid with | some "" => none | other => other
  let marker ← getOptStr j "marker"
  let sender ← getStr j "sender"
  let re ← getStrList j "re"
  let after ← getStrList j "after"
  let sup ← getStrList j "supersedes"
  let blocks ←
    match getField j "blocks" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseVerifiedBlock
    | _ => .error "hail.blocks must be array"
  let govBody ←
    match getField j "gov_body" with
    | none | some .null => .ok none
    | some gb => do .ok (some (← parseGovBody gb))
  let selfBody ←
    match getField j "self_body" with
    | none | some .null => .ok none
    | some sb => do .ok (some (← parseSelfBody sb))
  let matter ← getOptStr j "matter"
  let matterName ← getOptStr j "matter_name"
  let matterTitle ← getOptStr j "matter_title"
  let matterTeam ← getOptStr j "matter_team"
  let matterParent ← getOptStr j "matter_parent"
  let matterServes ← getStrList j "matter_serves"
  let matterTags ← getStrList j "matter_tags"
  let matterStatus ← getOptStr j "matter_status"
  let session ← getOptStr j "session"
  let toRaw ← getOptStr j "to_raw"
  let isKnownMarker ← getBool j "is_known_marker" true
  let hasKind ← getBool j "has_kind" false
  let kind ← getOptStr j "kind"
  let raisedBy ← getOptStr j "raised_by"
  let decideBy ← getOptStr j "decide_by"
  let dueBy ← getOptStr j "due_by"
  let writtenAt ← getOptStr j "written_at"
  let receipt ← getOptStr j "receipt"
  let options ← getStrList j "options"
  let forTeam ← getOptStr j "for_team"
  let answer ← getOptStr j "answer"
  let scope ← getOptStr j "scope"
  let takeUp ← getOptStr j "take_up"
  let handBack ← getOptStr j "hand_back"
  let subjects ← getStrList j "subjects"
  let bot ← getOptStr j "bot"
  let sessionHdr ← getOptStr j "session_hdr"
  let skills ← getStrList j "skills"
  let usageBody ←
    match getField j "usage_body" with
    | none | some .null => .ok none
    | some ub => do .ok (some (← parseUsageBody ub))
  .ok { path := path, sha256 := sha, verdict := verdict, readableId := readableId,
        marker := marker, sender := sender, re := re, after := after, supersedes := sup,
        blocks := blocks, govBody := govBody, selfBody := selfBody,
        matter := matter, matterName := matterName, matterTitle := matterTitle,
        matterTeam := matterTeam, matterParent := matterParent,
        matterServes := matterServes, matterTags := matterTags, matterStatus := matterStatus,
        session := session, toRaw := toRaw, isKnownMarker := isKnownMarker, hasKind := hasKind,
        kind := kind, raisedBy := raisedBy, decideBy := decideBy, dueBy := dueBy,
        writtenAt := writtenAt, receipt := receipt, options := options, forTeam := forTeam,
        answer := answer, scope := scope, takeUp := takeUp, handBack := handBack,
        subjects := subjects, bot := bot, sessionHdr := sessionHdr, skills := skills,
        usageBody := usageBody }

def parseCommitInput (j : Json) : Except String CommitInput := do
  match getField j "adds" with
  | none | some .null => .ok { adds := [] }
  | some (.arr xs) => do .ok { adds := ← xs.mapM parseHailInput }
  | _ => .error "commit.adds must be array"

def parsePinInput (j : Json) : Except String PinInput := do
  let rid ← getStr j "record_id"
  let rks ← getOptStrList j "root_keys"
  .ok { recordId := rid, rootKeys := rks }

def parseHoldsQuery (j : Json) : Except String HoldsQuery := do
  let who ← getStr j "who"
  let act ← getStr j "act"
  let to ← getStr j "to"
  let marker ← getOptStr j "marker"
  let re ← getOptStr j "re"
  .ok { who := who, act := act, to := to, marker := marker, re := re }

def parseRecordInput (j : Json) : Except String RecordInput := do
  let complete ← getBool j "complete" true
  let pin ←
    match getField j "pin" with
    | none | some .null => .ok none
    | some p => do .ok (some (← parsePinInput p))
  let commits ←
    match getField j "commits" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseCommitInput
    | _ => .error "commits must be array"
  let holdsQueries ←
    match getField j "holds_queries" with
    | none | some .null => .ok []
    | some (.arr xs) => xs.mapM parseHoldsQuery
    | _ => .error "holds_queries must be array"
  .ok { complete := complete, pin := pin, commits := commits, holdsQueries := holdsQueries }

private def optStrJson : Option String → Json
  | none => .null
  | some s => .str s

private def optStrListJson : Option (List String) → Json
  | none => .null
  | some xs => .arr (xs.map .str)

def outputToJson : ReplayOutput → Json
  | .halt code fact =>
    .obj [("verdict", .str "halt"), ("halt", .str code), ("fact", .str fact)]
  | .read recordId head hails own keys matters asks stops away owed sessions usage holdsResults =>
    .obj [
      ("verdict", .str "read"),
      ("record-id", .str recordId),
      ("head", .str head),
      ("hails", .arr (hails.map fun h =>
        .obj [
          ("id", .str h.id),
          ("path", optStrJson h.path),
          ("sha256", .str h.sha256),
          ("marker", optStrJson h.marker),
          ("result", .str h.result),
          ("code", optStrJson h.code),
          ("fact", optStrJson h.fact),
          ("by", optStrJson h.byId),
          ("cover", optStrJson h.cover),
          ("signer", optStrJson h.signer),
          ("keys", optStrListJson h.keys),
          ("rules", .arr (h.rules.map .str))
        ])),
      ("own", .obj (own.map fun (k, v) => (k, .str v))),
      ("keys", .arr (keys.map fun k =>
        .obj [
          ("holder", .str k.holder),
          ("public", .str k.publicKey),
          ("namespaces", .arr (k.namespaces.map .str))
        ])),
      ("matters", .arr (matters.map fun m =>
        .obj [
          ("id", .str m.id),
          ("sha256", .str m.sha256),
          ("name", .str m.name),
          ("title", .str m.title),
          ("team", optStrJson m.team),
          ("parent", optStrJson m.parent),
          ("serves", .arr (m.serves.map .str)),
          ("tags", .arr (m.tags.map .str)),
          ("status", .str m.status)
        ])),
      ("asks", .arr (asks.map fun a =>
        .obj [
          ("id", .str a.id),
          ("sha256", .str a.sha256),
          ("state", .str a.state),
          ("decision", optStrJson a.decision),
          ("claim", optStrJson a.claim),
          ("lapsed", .bool a.lapsed),
          ("taker", optStrJson a.taker)
        ])),
      ("stops", .arr (stops.map fun stp =>
        .obj [("id", .str stp.id), ("sha256", .str stp.sha256)])),
      ("away", .bool away),
      ("owed", .arr (owed.map fun o =>
        .obj [
          ("id", .str o.id),
          ("sha256", .str o.sha256),
          ("by", .str o.byWho),
          ("what", .str o.what)
        ])),
      ("sessions", .arr (sessions.map fun s =>
        .obj [
          ("bot", .str s.bot),
          ("session", .str s.session),
          ("id", .str s.id),
          ("sha256", .str s.sha256),
          ("holds", .arr (s.holds.map .str))
        ])),
      ("usage", .arr (usage.map fun u =>
        .obj [
          ("id", .str u.id),
          ("sha256", .str u.sha256),
          ("bot", .str u.bot),
          ("session", .str u.session),
          ("by", .str u.byWho),
          ("mode", .str u.mode),
          ("matter", optStrJson u.matter),
          ("re", .arr (u.re.map .str)),
          ("at", .str u.atTime),
          ("adds", .obj (u.adds.map fun (mName, ctrs) =>
            (mName, .obj (ctrs.map fun (cName, v) => (cName, .num (Int.ofNat v)))))),
          ("marks", .arr (u.marks.map .str))
        ])),
      ("holds_results", .arr (holdsResults.map .bool))
    ]

end HailProofs.Oracle
