import PNP.TM.MarkedFieldAccess
import PNP.TM.FramedAffine

/-! Append the live accumulator plus a fixed offset to a preserved marked
bank. The accumulator is reset to zero and the binary output survives. -/
namespace PNP.TM.MarkedFieldExtend

open PNP.Strings PNP.Complexity Tape FramedOutput MarkedFieldOutput FixedFrameScan

def machine (depth offset : Nat) :=
  seq (through (FramedAffine.offsetMachine offset) depth) (MarkedFieldCopy.save depth)
def runtime (fields : List (List Symbol)) (offset index written : Nat) : Nat :=
  FramedAffine.offsetRuntime offset index written+2*volume fields+4*fields.length+
    MarkedFieldCopy.saveRuntime fields (index+offset) written

theorem run (fields : List (List Symbol)) (offset index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hc : Clean fields) :
    ∃ k, k≤runtime fields offset index word.length ∧
      steps (machine fields.length offset) ⟨.running (machine fields.length offset).start,
        tape fields (RemoteAdd.suffix index word (offset+spare+2) right) left⟩ k=
          ⟨.halted .accept,tape (fields++[List.replicate (index+offset) .one])
            (RemoteAdd.suffix 0 word (spare+1) right) left⟩ := by
  obtain ⟨a,ha,ht⟩ := FramedAffine.offset_run offset index word (spare+1) (frame fields left) right
  obtain ⟨b,hb,hu⟩ := through_run (FramedAffine.offsetMachine offset) fields _ _ left a hc ht
  obtain ⟨c,hc',hv⟩ := MarkedFieldCopy.save_run fields (index+offset) word spare left right hc
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (through (FramedAffine.offsetMachine offset) fields.length)
    (MarkedFieldCopy.save fields.length) _ _ _ b c .accept hu hv
  refine ⟨k,by simp only [runtime]; omega,?_⟩
  simpa only [Nat.add_assoc] using hr

def polynomial (offset : Nat) : Polynomial :=
  Polynomial.add (FramedAffine.offsetPolynomial offset) [2*offset+8,8]

theorem runtime_le (fields : List (List Symbol)) (offset index written limit : Nat)
    (h : volume fields+fields.length+index+written≤limit) :
    runtime fields offset index written≤(polynomial offset).eval limit := by
  have ho := FramedAffine.offsetRuntime_le offset index written limit (by omega)
  simp only [runtime,MarkedFieldCopy.saveRuntime,polynomial,Polynomial.eval_add,
    Polynomial.eval,Nat.mul_zero,Nat.add_zero]
  omega

end PNP.TM.MarkedFieldExtend
