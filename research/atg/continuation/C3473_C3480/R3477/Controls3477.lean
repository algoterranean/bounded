import Signed3477
open ATG.R3477

def bits3477 (b:ByteArray):List Bool:=b.data.toList.map (· == 1)

#eval do
  let raw ← IO.FS.readBinFile "research/atg/continuation/C3473_C3480/R3477/sample.raw.bits"
  let proof ← IO.FS.readBinFile "research/atg/continuation/C3473_C3480/R3477/sample.er.bits"
  let F:=bits3477 raw
  let p:=bits3477 proof
  unless signCheck F (false::p)=some false do throw (IO.userError "actual historical parser ER failed")
  unless signCheck F (false::p.dropLast)=none do throw (IO.userError "truncated proof accepted")
  unless signCheck [true] [true,true]=some true do throw (IO.userError "empty true CNF failed")
  IO.println s!"actual historical signed checker PASS raw {F.length}, ER {p.length}; exact marked truncation and positive empty CNF"
