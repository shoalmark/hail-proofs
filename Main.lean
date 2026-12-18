import HailProofs

open HailProofs
open HailProofs.Json
open HailProofs.Oracle

private def processLine (line : String) : Except String String := do
  let j ← Json.parse line
  let recIn ← parseRecordInput j
  let out := replay recIn
  .ok (Json.render (outputToJson out))

private def runBatch (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO UInt32 := do
  let mut lineNo : Nat := 0
  while true do
    let raw ← stdin.getLine
    if raw.isEmpty then
      break
    let trimmed := raw.trimAscii.toString
    if trimmed.isEmpty then
      continue
    lineNo := lineNo + 1
    match processLine trimmed with
    | .ok outStr =>
      stdout.putStrLn outStr
    | .error err =>
      IO.eprintln s!"hail-oracle error on line {lineNo}: {err}"
      return 2
  stdout.flush
  return 0

private def runSelfTest : IO UInt32 := do
  -- Minimal self-contained smoke record: incomplete record halts with h-record-incomplete
  let incomplete : RecordInput := { complete := false, pin := none, commits := [] }
  match replay incomplete with
  | .halt "h-record-incomplete" "whole-chain" => pure ()
  | other =>
    IO.eprintln s!"self-test 1 failed: got {repr other}"
    return 1
  -- Minimal empty complete record halts with h-genesis
  let emptyRec : RecordInput := { complete := true, pin := none, commits := [] }
  match replay emptyRec with
  | .halt "h-genesis" "genesis-form" => pure ()
  | other =>
    IO.eprintln s!"self-test 2 failed: got {repr other}"
    return 1
  -- Minimal valid optional-signing genesis reads cleanly
  let govDoc : GovBody :=
    { kind := .personal
      signing := .optional
      hasRootKeys := false
      rootHolder := none
      rootKeys := []
      people := [{ name := "alice", role := some "owner", standing := none,
                   teams := [], matters := none, firstKey := none, grants := [] }]
      bots := []
      teams := []
      retiredPeople := []
      retiredIdentities := []
      retiredKeys := []
      revokedKeys := [] }
  let gHail : HailInput :=
    { path := "events/governance/0001.txt"
      sha256 := "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
      verdict := .pass
      readableId := some "20261210T100000Z-aaaaaa"
      marker := some "GOVERNANCE"
      sender := "person.alice"
      re := ["none"]
      after := ["none"]
      supersedes := []
      blocks := []
      govBody := some govDoc
      selfBody := none
      matter := none
      matterName := none
      matterTitle := none
      matterTeam := none
      matterParent := none
      matterServes := []
      matterTags := []
      matterStatus := none }
  let validRec : RecordInput := { complete := true, pin := none, commits := [{ adds := [gHail] }] }
  match replay validRec with
  | .read rid head rows _ _ _ _ _ _ _ _ _ _ =>
    if rid != gHail.sha256 || head != "20261210T100000Z-aaaaaa" || rows.length != 1 then
      IO.eprintln "self-test 3 failed: unexpected read projection"
      return 1
  | other =>
    IO.eprintln s!"self-test 3 failed: got {repr other}"
    return 1
  -- JSON roundtrip smoke check
  match Json.parse "{\"ok\":true,\"n\":-42,\"xs\":[\"a\\nb\",null]}" with
  | .ok j =>
    if Json.render j != "{\"ok\":true,\"n\":-42,\"xs\":[\"a\\nb\",null]}" then
      IO.eprintln s!"self-test 4 failed: rendered {Json.render j}"
      return 1
  | .error e =>
    IO.eprintln s!"self-test 4 failed: {e}"
    return 1
  IO.println "hail-oracle self-test: 4/4 passed"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-test"] => runSelfTest
  | ["--batch"] =>
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    runBatch stdin stdout
  | [] =>
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    let input ← stdin.readToEnd
    match processLine input.trimAscii.toString with
    | .ok outStr =>
      stdout.putStrLn outStr
      stdout.flush
      return 0
    | .error err =>
      IO.eprintln s!"hail-oracle error: {err}"
      return 2
  | _ =>
    IO.eprintln "usage: hail-oracle [--batch | --self-test]"
    return 2
