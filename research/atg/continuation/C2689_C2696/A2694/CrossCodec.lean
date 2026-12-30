import RawGuard
namespace ATG.PaperII.RawGuard2694
open PCMClocked PCMEnum

def readBits (name : String) : IO Word := do
  let raw ← IO.FS.readBinFile ("research/atg/continuation/C2689_C2696/A2694/"++name)
  if !(raw.data.all fun b=>b==0 || b==1) then throw (IO.userError "not bits")
  pure (raw.data.toList.map (·==1))

def cross : IO Unit := do
  let E ← readBits "cross-code.bits"
  let F ← readBits "cross-input.bits"
  let w ← readBits "cross-cert.bits"
  let some c := decodeCert w | throw (IO.userError "cert frame reject")
  if searchCert ⟨E,[]⟩ F c == some [true,false] then
    IO.println "actual historical Lean searchCert accepted Python physical search trace; exact output 10"
  else throw (IO.userError "historical searchCert rejected")
#eval cross
end ATG.PaperII.RawGuard2694
