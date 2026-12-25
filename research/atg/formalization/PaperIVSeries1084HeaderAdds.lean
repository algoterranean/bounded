import PaperIVSeries1084ConcreteGate
import PaperIVSeries1084GeneratedFields
import PaperIVSeries1084Eval

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1079
set_option maxHeartbeats 3000000

theorem generated_header_adds (l n : Nat) (X : List Bool) (hn:n<2^l) :
    let N:=numEnv l (checkerWitness n).length (checkerBit n)
    let S:=strEnv X (packedReference l n)
    let k:=kT (free 0)
    let h:=hT (free 0)
    let t:=free 1
    Eval listModel N S (opAdd k (nE 0) (nE 3) (nE 1) (gateBaseT k h t (nE 0)) 0) ∧
    Eval listModel N S (opAdd k (nE 1) (nE 1) (nE 2) (gateBaseT k h t (nE 1)) 0) := by
  dsimp only
  let N:=numEnv l (checkerWitness n).length (checkerBit n)
  let S:=strEnv X (packedReference l n)
  let k:=kT (free 0)
  let h:=hT (free 0)
  let t:=free 1
  have hg0 : 0<GateCount l n:=by unfold GateCount;omega
  have hg1 : 1<GateCount l n:=by unfold GateCount;omega
  have hfield (r:Nat) (hr:r<8) : r<FieldCount l n:=by unfold FieldCount primaryCount;omega
  have hk : ev N S k 0=refK l:=rfl
  have hS : S 0=packedReference l n:=rfl
  have ha (g:Nat) : ev N S (gateBaseT k h t (nE g)) 0=Aux l n g :=by
    rw [show gateBaseT k h t (nE g)=add (mainCountT h t) (mul (nE g) (add (mul (nE 3) k) (nE 3))) by rfl,
      ev_add,ev_main,ev_mul,ev_num,ev_add,ev_mul,ev_num,hk]
    rfl
  obtain ⟨h0,h1,h2,h3,_,_,_,_⟩:=global_fields l n
  have hg:=global_gates l n
  constructor
  · apply actual_add_gate l n 0 hn N S k (nE 0) (nE 3) (nE 1) _ 0 hk hS hg0
    · exact hg.1
    · exact ha 0
    · exact hfield 0 (by decide)
    · exact hfield 3 (by decide)
    · exact hfield 1 (by decide)
    · change F l n 0+F l n 3=F l n 1
      rw [h0,h3,h1]
  · apply actual_add_gate l n 1 hn N S k (nE 1) (nE 1) (nE 2) _ 0 hk hS hg1
    · exact hg.2
    · exact ha 1
    · exact hfield 1 (by decide)
    · exact hfield 1 (by decide)
    · exact hfield 2 (by decide)
    · change F l n 1+F l n 1=F l n 2
      rw [h1,h2];omega

end ATG.PaperIVSeries1084
