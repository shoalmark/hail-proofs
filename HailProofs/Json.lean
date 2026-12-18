/-!
# Minimal Pure-`Init` JSON Parser, Canonical Equality, and Renderer

Zero external dependencies (no Mathlib, no `import Lean`, no `unsafe`, no `partial`).
Every recursive parser function is fuel-bounded so it is kernel-total and auditable.
-/

namespace HailProofs.Json

inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Repr

/-- Exact structural equality on `Json` (for `tables-kept`, keys are sorted before comparison). -/
def Json.beq : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr xs, .arr ys => listBeq xs ys
  | .obj xs, .obj ys => kvListBeq xs ys
  | _, _ => false
where
  listBeq : List Json → List Json → Bool
    | [], [] => true
    | x :: xs, y :: ys => Json.beq x y && listBeq xs ys
    | _, _ => false
  kvListBeq : List (String × Json) → List (String × Json) → Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys => k1 == k2 && Json.beq v1 v2 && kvListBeq xs ys
    | _, _ => false

instance : BEq Json := ⟨Json.beq⟩

theorem Json.beq_refl : ∀ (j : Json), Json.beq j j = true
  | .null => rfl
  | .bool b => by simp [Json.beq]
  | .num n => by simp [Json.beq]
  | .str s => by simp [Json.beq]
  | .arr xs => listBeq_refl xs
  | .obj kvs => kvListBeq_refl kvs
where
  listBeq_refl : ∀ (xs : List Json), Json.beq.listBeq xs xs = true
    | [] => rfl
    | x :: xs => by simp [Json.beq.listBeq, Json.beq_refl x, listBeq_refl xs]
  kvListBeq_refl : ∀ (kvs : List (String × Json)), Json.beq.kvListBeq kvs kvs = true
    | [] => rfl
    | (k, v) :: kvs => by simp [Json.beq.kvListBeq, Json.beq_refl v, kvListBeq_refl kvs]

/-- Unicode code-point lexicographic order on strings (matches Python `sorted`). -/
def strLt (a b : String) : Bool :=
  go a.toList b.toList
where
  go : List Char → List Char → Bool
    | [], [] => false
    | [], _ :: _ => true
    | _ :: _, [] => false
    | c1 :: cs1, c2 :: cs2 =>
      if c1.toNat < c2.toNat then true
      else if c2.toNat < c1.toNat then false
      else go cs1 cs2

/-- Insertion sort by key (stable, total, pure `Init`). -/
def insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertBy lt x ys

def sortBy {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy lt x (sortBy lt xs)

/-- Canonicalize a `Json` value by recursively sorting object entries by key. -/
def canonical : Json → Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num n
  | .str s => .str s
  | .arr xs => .arr (canonList xs)
  | .obj kvs => .obj (sortBy (fun a b => strLt a.1 b.1) (canonKvs kvs))
where
  canonList : List Json → List Json
    | [] => []
    | x :: xs => canonical x :: canonList xs
  canonKvs : List (String × Json) → List (String × Json)
    | [] => []
    | (k, v) :: xs => (k, canonical v) :: canonKvs xs

/-- Structural equality modulo object key order. -/
def canonEq (a b : Json) : Bool :=
  Json.beq (canonical a) (canonical b)

-- ============================================================================
-- JSON Accessor Helpers
-- ============================================================================

def getObj? : Json → Option (List (String × Json))
  | .obj kvs => some kvs
  | _ => none

def getArr? : Json → Option (List Json)
  | .arr xs => some xs
  | _ => none

def getStr? : Json → Option String
  | .str s => some s
  | _ => none

def getBool? : Json → Option Bool
  | .bool b => some b
  | _ => none

def getInt? : Json → Option Int
  | .num n => some n
  | _ => none

def lookupField (kvs : List (String × Json)) (key : String) : Option Json :=
  match kvs.find? (fun kv => kv.1 == key) with
  | some (_, v) => some v
  | none => none

def getField (j : Json) (key : String) : Option Json :=
  match j with
  | .obj kvs => lookupField kvs key
  | _ => none

def getStr (j : Json) (key : String) : Except String String :=
  match getField j key with
  | some (.str s) => .ok s
  | _ => .error s!"missing or non-string field '{key}'"

def getOptStr (j : Json) (key : String) : Except String (Option String) :=
  match getField j key with
  | none => .ok none
  | some .null => .ok none
  | some (.str s) => .ok (some s)
  | _ => .error s!"field '{key}' must be string or null"

def getBool (j : Json) (key : String) (default : Bool := false) : Except String Bool :=
  match getField j key with
  | none => .ok default
  | some (.bool b) => .ok b
  | _ => .error s!"field '{key}' must be bool"

def getStrList (j : Json) (key : String) : Except String (List String) :=
  match getField j key with
  | none => .ok []
  | some .null => .ok []
  | some (.arr xs) =>
    xs.mapM fun x =>
      match x with
      | .str s => .ok s
      | _ => .error s!"non-string element in array '{key}'"
  | _ => .error s!"field '{key}' must be array of strings"

def getOptStrList (j : Json) (key : String) : Except String (Option (List String)) :=
  match getField j key with
  | none => .ok none
  | some .null => .ok none
  | some (.arr xs) => do
    let ys ← xs.mapM fun x =>
      match x with
      | .str s => .ok s
      | _ => .error s!"non-string element in array '{key}'"
    .ok (some ys)
  | _ => .error s!"field '{key}' must be array of strings or null"

-- ============================================================================
-- JSON Renderer
-- ============================================================================

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

private def escapeChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
    let n := c.toNat
    if n < 0x20 then
      String.ofList ['\\', 'u', '0', '0', hexDigit (n / 16), hexDigit (n % 16)]
    else
      String.singleton c

def escapeString (s : String) : String :=
  "\"" ++ String.join (s.toList.map escapeChar) ++ "\""

def render : Json → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .num n => toString n
  | .str s => escapeString s
  | .arr xs => "[" ++ String.intercalate "," (renderList xs) ++ "]"
  | .obj kvs => "{" ++ String.intercalate "," (renderKvs kvs) ++ "}"
where
  renderList : List Json → List String
    | [] => []
    | x :: xs => render x :: renderList xs
  renderKvs : List (String × Json) → List String
    | [] => []
    | (k, v) :: xs => (escapeString k ++ ":" ++ render v) :: renderKvs xs

-- ============================================================================
-- Total Fuel-Bounded JSON Parser (Array Char cursor)
-- ============================================================================

private def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def skipWs (arr : Array Char) (idx : Nat) : Nat :=
  go (arr.size - idx) idx
where
  go : Nat → Nat → Nat
    | 0, i => i
    | fuel + 1, i =>
      if h : i < arr.size then
        if isWs arr[i] then go fuel (i + 1) else i
      else i

private def hexVal (c : Char) : Option Nat :=
  let n := c.toNat
  if '0'.toNat ≤ n && n ≤ '9'.toNat then some (n - '0'.toNat)
  else if 'a'.toNat ≤ n && n ≤ 'f'.toNat then some (10 + n - 'a'.toNat)
  else if 'A'.toNat ≤ n && n ≤ 'F'.toNat then some (10 + n - 'A'.toNat)
  else none

private def parseHex4 (arr : Array Char) (idx : Nat) : Except String (Nat × Nat) :=
  if h : idx + 3 < arr.size then
    match hexVal arr[idx], hexVal arr[idx + 1], hexVal arr[idx + 2], hexVal arr[idx + 3] with
    | some a, some b, some c, some d =>
      .ok (a * 4096 + b * 256 + c * 16 + d, idx + 4)
    | _, _, _, _ => .error s!"invalid \\uXXXX escape at {idx}"
  else
    .error s!"truncated \\uXXXX escape at {idx}"

private def parseString (arr : Array Char) (start : Nat) : Except String (String × Nat) :=
  if h : start < arr.size then
    if arr[start] != '"' then .error s!"expected '\"' at {start}"
    else go (arr.size - start) (start + 1) []
  else
    .error "unexpected EOF while parsing string"
where
  go : Nat → Nat → List Char → Except String (String × Nat)
    | 0, i, _ => .error s!"unterminated string at {i}"
    | fuel + 1, i, acc =>
      if h : i < arr.size then
        let c := arr[i]
        if c == '"' then
          .ok (String.ofList acc.reverse, i + 1)
        else if c == '\\' then
          if h2 : i + 1 < arr.size then
            let esc := arr[i + 1]
            match esc with
            | '"' => go fuel (i + 2) ('"' :: acc)
            | '\\' => go fuel (i + 2) ('\\' :: acc)
            | '/' => go fuel (i + 2) ('/' :: acc)
            | 'b' => go fuel (i + 2) (Char.ofNat 0x08 :: acc)
            | 'f' => go fuel (i + 2) (Char.ofNat 0x0C :: acc)
            | 'n' => go fuel (i + 2) ('\n' :: acc)
            | 'r' => go fuel (i + 2) ('\r' :: acc)
            | 't' => go fuel (i + 2) ('\t' :: acc)
            | 'u' => do
              let (code, j) ← parseHex4 arr (i + 2)
              if 0xD800 ≤ code && code ≤ 0xDBFF then
                -- UTF-16 surrogate pair
                if h3 : j + 1 < arr.size then
                  if arr[j] == '\\' && arr[j + 1] == 'u' then do
                    let (low, k) ← parseHex4 arr (j + 2)
                    if 0xDC00 ≤ low && low ≤ 0xDFFF then
                      let cp := 0x10000 + (code - 0xD800) * 1024 + (low - 0xDC00)
                      go fuel k (Char.ofNat cp :: acc)
                    else
                      .error s!"invalid low surrogate at {j}"
                  else
                    .error s!"expected low surrogate at {j}"
                else
                  .error s!"truncated surrogate pair at {j}"
              else
                go fuel j (Char.ofNat code :: acc)
            | _ => .error s!"unknown escape '\\{esc}' at {i}"
          else
            .error s!"trailing backslash at {i}"
        else
          go fuel (i + 1) (c :: acc)
      else
        .error "unterminated string at EOF"

private def matchLit (arr : Array Char) (idx : Nat) (lit : String) : Option Nat :=
  go lit.toList idx
where
  go : List Char → Nat → Option Nat
    | [], i => some i
    | c :: cs, i =>
      if h : i < arr.size then
        if arr[i] == c then go cs (i + 1) else none
      else none

private def isDigit (c : Char) : Bool :=
  '0'.toNat ≤ c.toNat && c.toNat ≤ '9'.toNat

private def parseInt (arr : Array Char) (idx : Nat) : Except String (Int × Nat) :=
  let (neg, i0) :=
    if h : idx < arr.size then
      if arr[idx] == '-' then (true, idx + 1) else (false, idx)
    else (false, idx)
  let (digits, i1) := takeDigits (arr.size - i0) i0 0 false
  if !digits.2 then
    .error s!"invalid number at {idx}"
  else
    let v : Int := Int.ofNat digits.1
    .ok (if neg then -v else v, i1)
where
  takeDigits : Nat → Nat → Nat → Bool → (Nat × Bool) × Nat
    | 0, i, acc, any => ((acc, any), i)
    | fuel + 1, i, acc, any =>
      if h : i < arr.size then
        let c := arr[i]
        if isDigit c then
          takeDigits fuel (i + 1) (acc * 10 + (c.toNat - '0'.toNat)) true
        else
          ((acc, any), i)
      else
        ((acc, any), i)

private def parseValue (arr : Array Char) : Nat → Nat → Except String (Json × Nat)
  | 0, i => .error s!"JSON nesting/fuel limit exceeded at {i}"
  | fuel + 1, idx =>
    let i := skipWs arr idx
    if h : i < arr.size then
      let c := arr[i]
      if c == '"' then do
        let (s, j) ← parseString arr i
        .ok (.str s, j)
      else if c == '[' then
        let j := skipWs arr (i + 1)
        if hj : j < arr.size then
          if arr[j] == ']' then .ok (.arr [], j + 1)
          else parseArr fuel j []
        else .error "unterminated array"
      else if c == '{' then
        let j := skipWs arr (i + 1)
        if hj : j < arr.size then
          if arr[j] == '}' then .ok (.obj [], j + 1)
          else parseObj fuel j []
        else .error "unterminated object"
      else if c == 't' then
        match matchLit arr i "true" with
        | some j => .ok (.bool true, j)
        | none => .error s!"invalid token at {i}"
      else if c == 'f' then
        match matchLit arr i "false" with
        | some j => .ok (.bool false, j)
        | none => .error s!"invalid token at {i}"
      else if c == 'n' then
        match matchLit arr i "null" with
        | some j => .ok (.null, j)
        | none => .error s!"invalid token at {i}"
      else if c == '-' || isDigit c then do
        let (n, j) ← parseInt arr i
        .ok (.num n, j)
      else
        .error s!"unexpected character '{c}' at {i}"
    else
      .error "unexpected EOF"
where
  parseArr : Nat → Nat → List Json → Except String (Json × Nat)
    | 0, i, _ => .error s!"array fuel limit exceeded at {i}"
    | fuel + 1, i, acc => do
      let (v, j0) ← parseValue arr fuel i
      let j := skipWs arr j0
      if hj : j < arr.size then
        let c := arr[j]
        if c == ']' then .ok (.arr (v :: acc).reverse, j + 1)
        else if c == ',' then parseArr fuel (j + 1) (v :: acc)
        else .error s!"expected ',' or ']' at {j}"
      else .error "unterminated array"
  parseObj : Nat → Nat → List (String × Json) → Except String (Json × Nat)
    | 0, i, _ => .error s!"object fuel limit exceeded at {i}"
    | fuel + 1, i, acc => do
      let i' := skipWs arr i
      let (k, j0) ← parseString arr i'
      let j1 := skipWs arr j0
      if hj1 : j1 < arr.size then
        if arr[j1] != ':' then .error s!"expected ':' at {j1}"
        else do
          let (v, j2) ← parseValue arr fuel (j1 + 1)
          let j3 := skipWs arr j2
          if hj3 : j3 < arr.size then
            let c := arr[j3]
            if c == '}' then .ok (.obj ((k, v) :: acc).reverse, j3 + 1)
            else if c == ',' then parseObj fuel (j3 + 1) ((k, v) :: acc)
            else .error s!"expected ',' or '}}' at {j3}"
          else .error "unterminated object"
      else .error "unterminated object"

def parse (s : String) : Except String Json := do
  let arr := s.toList.toArray
  let (v, j0) ← parseValue arr (arr.size * 2 + 16) 0
  let j := skipWs arr j0
  if j == arr.size then .ok v
  else .error s!"trailing characters at {j}"

end HailProofs.Json
