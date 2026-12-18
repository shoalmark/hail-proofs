/-!
# Shared Core Types for hail/2 State-Machine Proof Kernels

Pure Lean 4 (`Init`/`Std` only, no external dependencies).
These types abstract over concrete byte formats (which are governed by
`envelope.toml` and `vocabulary.toml` + golden vectors) so the proof kernels
reason directly over the state-machine rules of `rules-1.toml` (rules-version 1).
-/

namespace HailProofs

/-- Canonical identifier of a hail file (when readable per `define.name-of-a-file`). -/
abbrev HailId := String

/-- Content hash (SHA-256) of a committed hail file. -/
abbrev Hash := String

/-- Repository-relative path of a file under `events/`. -/
abbrev Path := String

/-- Exact reference to a hail: its id and the SHA-256 hash of its file. -/
structure HailRef where
  id : HailId
  hash : Hash
  deriving DecidableEq, Repr, BEq

/-- A person or bot address in a record. -/
abbrev Address := String

/-- A public key identity `(type, 32-byte key)` (`define.key-unique`). -/
abbrev KeyId := String

/-- A key as written with its application (`define.key-of-a-block`). -/
structure KeySpec where
  keyId : KeyId
  app : Option String
  deriving DecidableEq, Repr, BEq

/-- The three namespaces of `rules-1.toml` (`define.namespace-of-a-marker`). -/
inductive Namespace where
  | hail
  | hailDecision
  | hailGovernance
  deriving DecidableEq, Repr, BEq

/-- Signing mode of a governing state (`define.record-fixed`). -/
inductive SigningMode where
  | optional
  | enforced
  deriving DecidableEq, Repr, BEq

/-- Record kind (`define.record-fixed`). -/
inductive RecordKind where
  | personal
  | org
  | channel
  deriving DecidableEq, Repr, BEq

/-- Own-reading verdict for a single hail (`define.own-reading`). -/
inductive OwnReading where
  | pass
  | fault (code : String)
  | notJudged (cause : String)
  deriving DecidableEq, Repr, BEq

end HailProofs
