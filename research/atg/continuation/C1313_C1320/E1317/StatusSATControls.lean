import StatusSAT
namespace ATG.PaperII.StatusSAT1317.Controls
open PaperI.Native ATG.PaperII.StatusSAT1317
def exampleFormula:Bits:=(ATG.PaperII.encodeCNF [[⟨0,true⟩]]).dropLast

def physicalCheck (a F:Bits) (b:Bool) (T:Nat):Bool:=
  let z:=PositiveNativeRecord1276.Standalone.iterate (step .decision (some code) F)
    (KeyMove.initialCfg (a++[b]) [] T) (elapsed a F b)
  z.state==code.q

#eval physicalCheck [] [] true 32
#eval physicalCheck [] [] false 32
#eval physicalCheck [true] exampleFormula true 128
#eval physicalCheck [false] exampleFormula true 128
#eval physicalCheck [true] exampleFormula false 128

example:physicalCheck [] [] true 32=true:=by native_decide
example:physicalCheck [] [] false 32=false:=by native_decide
example:physicalCheck [true] exampleFormula true 128=true:=by native_decide
example:physicalCheck [false] exampleFormula true 128=false:=by native_decide
example:physicalCheck [true] exampleFormula false 128=false:=by native_decide

end ATG.PaperII.StatusSAT1317.Controls
