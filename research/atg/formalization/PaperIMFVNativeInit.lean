import PaperIMFVQueueTape
import PaperIMFVQueueValue

/-! Actual native initialization, unary header tally. This uses the
physical independent hidden-origin work tapes, not a high-level
integer register. -/
namespace PaperI.MFV.NativeSolver
open PaperI.Native PaperI.NativeSATTape PaperI.NativeFormula
open ATG.PaperII.PCMDecisionTwin
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add)
noncomputable section
set_option maxHeartbeats 1600000

theorem blank_queue (T : Nat) : queueTape T 1 []=List.replicate (T+1) 0 := by
  simp [queueTape,List.replicate_succ]

theorem raw_data_symbol (F : Bits) (j : Nat) (hj:j<F.length) :
    inputSymbol F (j+1)=digit (F.getD j false) := by
  unfold inputSymbol digit
  simp [show ¬j+1=0 by omega,show j+1≤F.length by omega]

theorem start_mfv (T : Nat) (F : Bits) :
    step .decision (some nativeCode) F (initial .decision (some nativeCode) T)=
      cfg T 1 1 1 1 (queueTape T 1 []) (queueTape T 1 []) := by
  unfold nativeCode
  rw [initial_cfg spec]
  change step .decision (some nativeCode) F (cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0))=_
  rw [tick _ _ _ _ _ _ _ _ (by decide) (by simp) (by simp)]
  simp [actRaw,inputSymbol,moveInput,moveHead,set_same,blank_queue]

theorem header_step (T a j : Nat) (F : Bits) (hj:j<a) (hf:a≤F.length) (hT:j<T)
    (htrue:F.getD j false=true) :
    step .decision (some nativeCode) F
      (cfg T 1 (j+1) 1 (j+1) (queueTape T 1 []) (queueTape T 1 (List.replicate j false))) =
      cfg T 1 (j+2) 1 (j+2) (queueTape T 1 []) (queueTape T 1 (List.replicate (j+1) false)) := by
  rw [tick _ _ _ _ _ _ _ _ (by decide) (queueTape_good _ _ _ _) (queueTape_good _ _ _ _)]
  have ha: (queueTape T 1 []).getD 1 0=0 := queueTape_after _ _ _ _ (by simp)
  have hb: (queueTape T 1 (List.replicate j false)).getD (j+1) 0=0 :=
    queueTape_after _ _ _ _ (by simp;omega)
  have hset:=queueTape_append T 1 (List.replicate j false) false (by simp;omega)
  simp only [List.length_replicate] at hset
  have hSA:(queueTape T 1 []).set 1 0=queueTape T 1 [] := by rw [←ha,set_same]
  have hSB:(queueTape T 1 (List.replicate j false)).set (j+1) 1=queueTape T 1 (List.replicate (j+1) false) := by
    calc
      _=(queueTape T 1 (List.replicate j false)).set (1+j) (digit false) := by rw [show j+1=1+j by omega];rfl
      _=queueTape T 1 (List.replicate j false++[false]) := hset
      _=_ := by rw [List.replicate_succ']
  rw [raw_data_symbol _ _ (by omega),htrue,ha,hb]
  simp [actRaw,digit,bitNat,moveInput,moveHead,Nat.min_eq_right (show j+2≤F.length+1 by omega),hSA,hSB,Nat.add_assoc] <;> omega

theorem header_scan (T a j : Nat) (F : Bits) (hj:j≤a) (hf:a≤F.length) (hT:j≤T)
    (htrue:∀ k<a,F.getD k false=true) :
    iter (step .decision (some nativeCode) F)
      (cfg T 1 1 1 1 (queueTape T 1 []) (queueTape T 1 [])) j=
      cfg T 1 (j+1) 1 (j+1) (queueTape T 1 []) (queueTape T 1 (List.replicate j false)) := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [iter_add,ih (by omega) (by omega)]
    simpa [iter,Nat.add_assoc] using header_step T a j F (by omega) hf (by omega) (htrue j (by omega))

#print axioms blank_queue
#print axioms raw_data_symbol
#print axioms start_mfv
#print axioms header_step
#print axioms header_scan
end
end PaperI.MFV.NativeSolver
