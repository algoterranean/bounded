import Comprehension3510
import BinaryPVInheritedInduction
namespace G3510
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBoundedInduction ATG.BinaryPVBaseAxioms ATG.BinaryPVSharpSearch1071
open ATG.BinaryPVInheritedInduction
noncomputable section
set_option maxHeartbeats 2000000

theorem closeAll_elim (M:Structure):∀{n:Nat}(q:Form n),
    Holds M Fin.elim0 (closeAll q)→∀x:Env M n,Holds M x q
  | 0,q,h,x=>by
    have he:x=Fin.elim0:=by funext j;exact Fin.elim0 j
    rw [he];exact h
  | n+1,q,h,x=>by
    let y:=x 0
    let tail:Env M n:=fun j=>x j.succ
    have he:extend y tail=x:=by funext j;cases j using Fin.cases <;>rfl
    rw [←he]
    exact closeAll_elim M (.all q) h tail y

def ClosedOpenTruth (M:Structure):Prop:=
  ∀ {n:Nat}(q:OpenFormula n),(∀x:Args n,standardEval x q)→
    Holds M Fin.elim0 (closeAll (embedOpen q))

theorem closed_open_iff (M:Structure):ClosedOpenTruth M↔UOpen M:=by
  constructor
  · intro h n q hs x
    exact closeAll_elim M _ (h q hs) x
  · intro h n q hs
    exact closeAll_true M _ (h q hs)

theorem universal_sharp_transfer {M:Structure}(HU:UOpen M){n:Nat}(p:ATG.BinaryPVSharpSearch1071.Sharp n)
    (h:∀x:Args n,Holds standardStructure x (bEmbed (sharpB p))):
    ∀x:Env M n,Holds M x (bEmbed (sharpB p)):=by
  intro x
  exact (sharp_test_model HU p x).mp (HU (OTest p) (fun y=>(test_standard p y).mpr (h y)) x)

theorem universal_sharp_closed {M:Structure}(HU:UOpen M){n:Nat}(p:ATG.BinaryPVSharpSearch1071.Sharp n)
    (h:Holds standardStructure Fin.elim0 (closeAll (bEmbed (sharpB p)))):
    Holds M Fin.elim0 (closeAll (bEmbed (sharpB p))):=
  closeAll_true M _ (universal_sharp_transfer HU p (closeAll_elim standardStructure _ h))

#print axioms closeAll_elim
#print axioms closed_open_iff
#print axioms universal_sharp_transfer
#print axioms universal_sharp_closed
end
end G3510
