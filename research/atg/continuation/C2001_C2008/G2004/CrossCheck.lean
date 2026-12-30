import PaperI
open PaperI.Native
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
def readBits (name : String) : IO Bits := do
  let a ← IO.FS.readBinFile ("/tmp/G2004-fixture/"++name)
  return a.data.toList.map (· == 1)
#eval do
  let E ← readBits "E"
  let F ← readBits "F"
  let W ← readBits "T"
  let K ← readBits "K"
  let raw := (unmark F).getD []
  let M := traceMachine .decision E
  let q := codeQ M
  let cs := makeChain (step .decision M raw) (initial .decision M 2) 2
  let exactW := packTrace .decision q raw.length 2 (rankRows q)
    (cs.map (encodeWire .decision q raw.length 2))
  let exactK := packClock 2 2 [oneHot 3 1,oneHot 3 2,oneHot 3 2]
  if !(checkPackedTrace .decision E F 2 W && checkPackedClock (raw.length+2) 2 2 K &&
       W==exactW && K==exactK) then throw (IO.userError "actual PaperI codec mismatch")
  IO.println ("actual PaperI codec check and byte-for-bit trace/clock equality PASS; sizes " ++
    toString W.length ++ "/" ++ toString K.length)
