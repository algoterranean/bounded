import PaperIIForwardActual2442
import OrdinaryCompiler2438
import ValuationLift

namespace ATG.PhysicalVerifier2455
open ATG.C2430 ATG.C2438 ATG.BinaryPVFormation ATG.BinaryPVCut
open ATG.PaperII.TupleCert2434 ATG.PaperII.ForwardStages2442
open ATG.PaperII.ForwardActual2442
open ATG.PaperII.FormedBound2434
open PNP.Complexity PNP.Strings PNP.TM
noncomputable section

def certOf {n : Nat} (W : Term n) (q : Term (n+1))
    (h : ∀ x w,evalTerm q (push w x)=1→w<evalTerm W x) :
    Cert (fun x => ∃ w,evalTerm q (push w x)=1) where
  bound := W
  test := .eq q (num 1)
  exact x := by
    constructor
    · rintro ⟨w,hw⟩
      refine ⟨w,(h x w hw).le,?_⟩
      change evalTerm q (push w x)=evalTerm (num 1) (push w x)
      rw [num_exact,hw]
    · rintro ⟨w,_,hw⟩
      refine ⟨w,?_⟩
      change evalTerm q (push w x)=evalTerm (num 1) (push w x) at hw
      simpa only [num_exact] using hw

/-- Extract the real fixed polynomial-time physical verifier of a
formed bounded matrix, with its exact self-delimiting input and fixed
certificate width. No Cook reduction is assumed. -/
theorem actual_fixed_verifier {n : Nat} (W : Term n) (q : Term (n+1))
    (h : ∀ x w,evalTerm q (push w x)=1→w<evalTerm W x) :
    ∃ (k : Nat) (tm : TM k) (width time : Polynomial),
      (∀ x w,evalTerm q (push w x)=1→w.size≤width.eval (rawTuple x).length) ∧
      (∀ x s, let raw:=encodeSD (rawTuple x) s
        (steps tm (initConfig tm raw) (time.eval raw.length)).state=.halted .accept ↔
          evalTerm q (push (decodeBits s) x)=1) := by
  let C:=certOf W q h
  obtain ⟨k,tm,hM,⟨time,hTime⟩⟩:=actual_check_inP nativeCodeRealizer_actual actual_trim_rep C
  obtain ⟨d,hd⟩:=cert_size C
  refine ⟨k,tm,polyPow d,time,?_,?_⟩
  · intro x w hw
    rw [polyPow_eval, ← Nat.size_eq_bits_len]
    apply hd (rawTuple x) w
    rw [raw_tuple_same,tuple_roundtrip]
    exact (h x w hw).le
  · intro x s
    dsimp only
    rw [←accepts_final tm _ _ (hTime _),(hM _).2,checkLang_exact]
    unfold certRel
    rw [raw_tuple_same,tuple_roundtrip]
    change (decodeBits s≤evalTerm W x ∧
      evalTerm q (push (decodeBits s) x)=evalTerm (num 1) (push (decodeBits s) x)) ↔ _
    rw [num_exact]
    exact ⟨fun hh=>hh.2,fun hh=>⟨(h x _ hh).le,hh⟩⟩

#print axioms certOf
#print axioms actual_fixed_verifier
end
end ATG.PhysicalVerifier2455
