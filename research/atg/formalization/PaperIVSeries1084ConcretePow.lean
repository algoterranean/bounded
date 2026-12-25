import PaperIVSeries1084StageComplete
import PaperIVSeries1084ConcreteGate
import PaperIVSeries1084GeneratedFields

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1082
set_option maxHeartbeats 5000000

/-- Actual generated arena accepts both checked multiplication gates of
every power row of every active stage, including any padded row. -/
theorem concrete_pow_gates (l n i : Nat) (X : List Bool) (outer : Bool)
    (hn:n<2^l) (hi:i<(checkerWitness n).length) :
    powGateAccepted
      (push i (numEnv l (checkerWitness n).length (checkerBit n)))
      (strEnv X (packedReference l n)) (kT (free 0)) (hT (free 0))
      (free 1) (fun e=>.var (e-1)) 1 outer := by
  let t:=(checkerWitness n).length
  let N:=push i (numEnv l t (checkerBit n))
  let S:=strEnv X (packedReference l n)
  let k:=kT (free 0)
  let h:=hT (free 0)
  let T:=free 1
  let I : E:=fun e=>.var (e-1)
  intro j hj _
  let J : E:=fun e=>.var (e-(1+1))
  let B:=fieldBase l i+15+(if outer then 6*refH l else 0)+6*j
  let g:=stageGateBase l i+10+(if outer then 2*refH l else 0)+2*j
  have hj' : j<refH l:=hj
  have hgg := pow_gates l n i j outer hi hj'
  change G l n g=mulGate (B+1) (B+1) (B+4) ∧ G l n (g+1)=mulGate (B+2) 6 (B+5) at hgg
  have hfields := power_fields l n i j outer hi hj'
  dsimp only at hfields
  have haddr : ∀ f,ev (push j N) S (powField h I J outer f) 2=B+f := by
    intro f
    rw [ev_power]
    rfl
  have haux : ∀ a,ev (push j N) S (gateBaseT k h T (powGate h I J outer a)) 2=Aux l n (g+a) := by
    intro a
    have hk : ev (push j N) S k 2=refK l:=rfl
    have hh : ev (push j N) S h 2=refH l:=rfl
    have ht : ev (push j N) S T 2=t:=rfl
    have hi0 : ev (push j N) S I 2=i:=rfl
    have hj0 : ev (push j N) S J 2=j:=rfl
    cases outer <;> simp [gateBaseT,mainCountT,strideT,powGate,gStage,gStrideT,
      ev_add,ev_mul,ev_num,ev_zero,hk,hh,ht,hi0,hj0,Aux,FieldCount,primaryCount,stageStride,
      g,stageGateBase,gateStride,t] <;> ring
  have hb (f : Nat) (hf:f<6) : B+f<FieldCount l n := by
    change powerAddr (refH l) i j outer f<8+t*(15+12*refH l)
    exact pow_addr_small _ _ _ _ _ _ hi hj' hf
  have hg (a : Nat) (ha:a<2) : g+a<GateCount l n := by
    have hrow : 10+(if outer then 2*refH l else 0)+2*j+a<gateStride l:=by
      unfold gateStride;cases outer <;> simp <;> omega
    have hm:=Nat.mul_le_mul_right (gateStride l) (by omega : i+1≤t)
    rw [Nat.add_mul,one_mul] at hm
    unfold g stageGateBase GateCount
    change 2+i*gateStride l+10+(if outer then 2*refH l else 0)+2*j+a<2+t*gateStride l
    omega
  have hglob : 6<FieldCount l n := by unfold FieldCount primaryCount;omega
  have hk : ev (push j N) S k 2=refK l:=rfl
  have hS : S 0=packedReference l n:=rfl
  change Eval listModel (push j N) S (opMul k (powField h I J outer 1) (powField h I J outer 1)
      (powField h I J outer 4) (gateBaseT k h T (powGate h I J outer 0)) 2) ∧
    Eval listModel (push j N) S (opMul k (powField h I J outer 2) (nE 6)
      (powField h I J outer 5) (gateBaseT k h T (powGate h I J outer 1)) 2)
  constructor
  · apply actual_mul_gate l n g hn _ _ _ _ _ _ _ _ hk hS
    · simpa using hg 0 (by decide)
    · simp only [haddr];exact hgg.1
    · simpa using haux 0
    · rw [haddr];exact hb 1 (by decide)
    · rw [haddr];exact hb 1 (by decide)
    · rw [haddr];exact hb 4 (by decide)
    · simp only [haddr]
      change F l n (powerAddr (refH l) i j outer 4)=
        F l n (powerAddr (refH l) i j outer 1)*F l n (powerAddr (refH l) i j outer 1)
      rw [hfields.2.2.2.2.1,hfields.2.1]
  · apply actual_mul_gate l n (g+1) hn _ _ _ _ _ _ _ _ hk hS
    · exact hg 1 (by decide)
    · simp only [haddr,ev_num];exact hgg.2
    · exact haux 1
    · rw [haddr];exact hb 2 (by decide)
    · rw [ev_num];exact hglob
    · rw [haddr];exact hb 5 (by decide)
    · simp only [haddr,ev_num]
      change F l n (powerAddr (refH l) i j outer 5)=
        F l n (powerAddr (refH l) i j outer 2)*F l n 6
      rw [hfields.2.2.2.2.2,hfields.2.2.1]
      rfl

end ATG.PaperIVSeries1084
