import RefutationOutput
namespace ATG.PaperII.FixedMachine2734
open PCMEnum PCMClocked ConePack

def readBits (name : String) : IO Word:=do
  let raw← IO.FS.readBinFile ("research/atg/continuation/C2729_C2736/A2734/"++name)
  if !(raw.data.all fun b=>b==0 || b==1) then throw (IO.userError "raw nonbit")
  return raw.data.toList.map (·==1)

def cross : IO Unit:=do
  let E←readBits "code.bits"
  let p0←readBits "p0.bits"
  let f0←readBits "f0.bits"
  let w0←readBits "record0.bits"
  let p1←readBits "p1.bits"
  let f1←readBits "f1.bits"
  let w1←readBits "record1.bits"
  let r:Routine:=⟨E,[]⟩
  if branchHistory 1 r p0 f0 w0 != some false then throw (IO.userError "original reject history failed")
  if branchHistory 1 r p1 f1 w1 != some true then throw (IO.userError "original accept history failed")
  IO.println "actual historical PCM decisionCert checked both complete branch histories: NO then YES"
#eval cross
end ATG.PaperII.FixedMachine2734
