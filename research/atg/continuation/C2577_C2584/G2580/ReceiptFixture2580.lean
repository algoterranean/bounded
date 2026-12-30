import NativeERSound2537
open NativeERSound2537
#eval do
  for tag in ["local0","local1"] do
    let rb ← IO.FS.readBinFile (tag++".raw.bits")
    let pb ← IO.FS.readBinFile (tag++".er.bits")
    let raw := rb.data.toList.map (·==1)
    let proof := pb.data.toList.map (·==1)
    unless checkRaw raw proof do throw (IO.userError "actual ER receipt rejected")
    if checkRaw raw (proof.take (proof.length-1)) then throw (IO.userError "accepted truncation")
    IO.println s!"PASS {tag} literal raw {raw.length}, native ER {proof.length}"
