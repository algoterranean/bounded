import PaperI
open PaperI.Native
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
def readBits (name : String) : IO Bits := do
  let a ← IO.FS.readBinFile ("/tmp/D2402-fixture/"++name)
  return a.data.toList.map (· == 1)
#eval do
  let E ← readBits "E"
  let F ← readBits "F"
  let raw := (unmark F).getD []
  let M := traceMachine .search E
  let q := codeQ M
  for t in List.range 8 do
    let W ← readBits ("W"++toString t)
    let cs := makeChain (step .search M raw) (initial .search M t) t
    let exactW := packTrace .search q raw.length t (rankRows q)
      (cs.map (encodeWire .search q raw.length t))
    if !(checkPackedTrace .search E F t W && W==exactW) then
      throw (IO.userError ("historical search prefix mismatch at "++toString t))
  IO.println "actual PaperI .search codec and frozen-terminal prefix equality PASS for horizons 0..7"
