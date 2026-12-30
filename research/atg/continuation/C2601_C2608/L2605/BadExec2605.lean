import NativePRDefault2605
import PaperIOrdinaryVerifier
import PaperITerminalFormula
namespace ATG.PAResearch.L2605
open ATG.TwoSorted Primrec PaperI.OrdinaryVerifier PaperI.Native PaperI.TerminalFormula

def rawBool (z w:Nat):Bool :=
  formEval (fun _=>0) (fun i=>if i=0 then z else w) ordinaryRawVerifierFormula

def satBool (z:Nat):Bool :=
  (List.range (2^(lenNat z+2))).any (fun w=>rawBool z w)

def rowSizeNat (q n t:Nat):Nat :=
  q+2+(n+2)+tapes .decision*(t+1)+2*tapes .decision*(t+1)
def traceSizeNat (q b n t:Nat):Nat :=
  (q+2)*b+(t+1)*rowSizeNat q n t+1

def recordBool (v:Bool) (e z q b n t Z:Nat):Bool :=
  formEval (fun i=>if i=0 then q else if i=1 then b else if i=2 then n else t)
    (fun i=>if i=0 then e else if i=1 then Z else z) (firstRecord v)

def terminalScan (v:Bool) (e z L n T Y:Nat):Bool :=
  (List.range (L+1)).any fun q=>
  (List.range (L+1)).any fun b=>
  (List.range (T+1)).any fun t=>
  (List.range Y).any fun Z=>recordBool v e z q b n t Z

def terminalBool (v:Bool) (e z d:Nat):Bool :=
  if z=0 then false else
    let L:=lenNat e
    let n:=lenNat z-1
    let T:=(n+2)^d
    let Y:=2^(traceSizeNat L L n T)
    terminalScan v e z L n T Y

def badBool (e d z:Nat):Bool :=
  (z != 0)&& !((terminalBool true e z d && satBool z) ||
    (terminalBool false e z d && !(satBool z)))

end ATG.PAResearch.L2605
