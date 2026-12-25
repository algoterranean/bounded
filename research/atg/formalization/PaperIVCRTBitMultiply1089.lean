import PaperIVCRTMerge1089
import PaperIVCoordinateAccum1088
namespace ATG.PaperIVCRTBitMultiply1089
open ATG.BinaryPVCut ATG.PaperIVCoordinate1088

/-- Repeated addition of a fixed-width large bit word, controlled by
a unary-small prime. Accumulator/carry and scans are explicit. -/
def mulSmall (M : List Bool) : List Unit → List Bool → Run
  | [],a => ⟨a,1⟩
  | _::ps,a =>
    let z := addPass a M false
    let u := mulSmall M ps z.bits
    ⟨u.bits,u.ticks+2*z.ticks+1⟩

theorem mulSmall_exact (M a : List Bool) (p : List Unit) (hw : a.length=M.length)
    (hb : decodeBits a+p.length*decodeBits M<2^a.length) :
    (mulSmall M p a).bits.length=a.length ∧
    decodeBits (mulSmall M p a).bits=decodeBits a+p.length*decodeBits M ∧
    (mulSmall M p a).ticks=(2*(a.length+1)+1)*p.length+1 := by
  induction p generalizing a with
  | nil => simp [mulSmall]
  | cons u p ih =>
    have hs : decodeBits a+decodeBits M<2^a.length := by
      simp only [List.length_cons,Nat.add_mul,one_mul] at hb
      omega
    obtain ⟨hl,ht,_⟩ := addPass_exact a M false hw
    obtain ⟨_,hv⟩ := addPass_no_overflow a M hw hs
    have hb' : decodeBits (addPass a M false).bits+p.length*decodeBits M<2^(addPass a M false).bits.length := by
      rw [hl,hv]
      simpa [Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hb
    obtain ⟨hl',hv',ht'⟩ := ih _ (hl.trans hw) hb'
    refine ⟨hl'.trans hl,?_,?_⟩
    · simp [mulSmall,hv',hv,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    · change (mulSmall M p (addPass a M false).bits).ticks+2*(addPass a M false).ticks+1=_
      rw [ht',hl,ht,List.length_cons]; ring

theorem mulSmall_zero (M : List Bool) (p : List Unit) (h : p.length*decodeBits M<2^M.length) :
    (mulSmall M p (zeroReg M.length)).bits.length=M.length ∧
      decodeBits (mulSmall M p (zeroReg M.length)).bits=p.length*decodeBits M ∧
      (mulSmall M p (zeroReg M.length)).ticks=(2*(M.length+1)+1)*p.length+1 := by
  have hb : decodeBits (zeroReg M.length)+p.length*decodeBits M<2^(zeroReg M.length).length := by
    simpa [zeroReg_decode,zeroReg_length] using h
  simpa [zeroReg_length,zeroReg_decode] using mulSmall_exact M (zeroReg M.length) p (zeroReg_length _) hb

#print axioms mulSmall_exact
#print axioms mulSmall_zero
end ATG.PaperIVCRTBitMultiply1089
