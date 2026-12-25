import PaperIVCRTSearch1089
import PaperIVCRTWidths1088
namespace ATG.PaperIVCRTMerge1089
open ATG.BinaryPVCut ATG.PaperIVCoordinate1088 ATG.PaperIVSmallRemainder1088
open ATG.PaperIVCRTSearch1089 ATG.PaperIVPrimeSupply1079

/-- The canonical CRT representative lies in the sequence of exactly
p candidates a+jM. No search on the full exponentially many values
is needed, even if M is large. -/
theorem canonical_candidate (p M a t : Nat) (hp : 0<p) (hM : 0<M)
    (ha : a<M) (hc : p.Coprime M) :
    ∃ j<p, (Nat.chineseRemainder hc t a).val=a+j*M := by
  let z := (Nat.chineseRemainder hc t a).val
  have hz : z<p*M := Nat.chineseRemainder_lt_mul hc t a (by omega) (by omega)
  have hm : z%M=a%M := (Nat.chineseRemainder hc t a).property.2
  rw [Nat.mod_eq_of_lt ha] at hm
  refine ⟨z/M, ?_, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hM).2 hz
  · have h := Nat.mod_add_div z M
    rw [hm] at h
    simpa [Nat.mul_comm] using h.symm

theorem canonical_unique (p M a t j : Nat)
    (hp : 0<p) (hM : 0<M) (ha : a<M) (hj : j<p) (hc : p.Coprime M)
    (ht : (a+j*M)%p=t%p) :
    a+j*M=(Nat.chineseRemainder hc t a).val := by
  let z := (Nat.chineseRemainder hc t a).val
  have hz : z<p*M := Nat.chineseRemainder_lt_mul hc t a (by omega) (by omega)
  have hz1 : z%p=t%p := (Nat.chineseRemainder hc t a).property.1
  have hz2 : z%M=a%M := (Nat.chineseRemainder hc t a).property.2
  have hm : (a+j*M)%M=a%M := by simp
  have hm1 : a+j*M ≡ z [MOD p] := ht.trans hz1.symm
  have hm2 : a+j*M ≡ z [MOD M] := hm.trans hz2.symm
  have hg := (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨hm1,hm2⟩
  have hj' : (j+1)*M ≤ p*M := Nat.mul_le_mul_right M (by omega)
  have hl : a+j*M<p*M := by rw [Nat.add_mul,one_mul] at hj'; omega
  exact hg.eq_of_lt_of_lt hl hz

/-- Candidate search uses exactly p attempts (fuel p-1). Under the
register-width invariant it returns the canonical CRT representative
and its pass cost is polynomial in the unary-small prime and bit width. -/
def merge (p target : List Unit) (a M : List Bool) : SearchRun :=
  search p target M p.tail a

theorem merge_correct (p target : List Unit) (a M : List Bool)
    (hp : 0<p.length) (hM : 0<decodeBits M)
    (ha : decodeBits a<decodeBits M) (ht : target.length<p.length)
    (hc : p.length.Coprime (decodeBits M))
    (hw : a.length=M.length) (hsize : p.length*decodeBits M<2^a.length) :
    (∃ w, (merge p target a M).value=some w ∧
      w.length=a.length ∧
      decodeBits w=(Nat.chineseRemainder hc target.length (decodeBits a)).val) ∧
    (merge p target a M).ticks≤
      p.length*((12*p.length+5)*a.length+1+2*(p.length+target.length+1)+2*(a.length+1)+1) := by
  have hf : p.tail.length+1=p.length := by
    cases p <;> simp_all
  have hm : (p.tail.length+1)*decodeBits M=p.length*decodeBits M := by rw [hf]
  have hb : decodeBits a+p.tail.length*decodeBits M<2^a.length := by
    rw [Nat.add_mul,one_mul] at hm
    omega
  obtain ⟨hex,hs,htime⟩ := search_spec p target M a p.tail hp ht hw hb
  obtain ⟨j,hj,hz⟩ := canonical_candidate p.length (decodeBits M) (decodeBits a) target.length hp hM ha hc
  have hmod : (decodeBits a+j*decodeBits M)%p.length=target.length := by
    rw [←hz]
    have hh : (Nat.chineseRemainder hc target.length (decodeBits a)).val%p.length=target.length%p.length :=
      (Nat.chineseRemainder hc target.length (decodeBits a)).property.1
    rwa [Nat.mod_eq_of_lt ht] at hh
  obtain ⟨w,he⟩ := hex.2 ⟨j,by omega,hmod⟩
  obtain ⟨hw',k,hk,hev,hmk⟩ := hs w he
  have hfin : decodeBits w=(Nat.chineseRemainder hc target.length (decodeBits a)).val := by
    rw [hev]
    exact canonical_unique _ _ _ _ _ hp hM ha (by omega) hc (by rw [←hev,hmk,Nat.mod_eq_of_lt ht])
  refine ⟨⟨w,he,hw',hfin⟩,?_⟩
  unfold merge
  rwa [hf] at htime

#print axioms canonical_candidate
#print axioms canonical_unique
#print axioms merge_correct
end ATG.PaperIVCRTMerge1089
