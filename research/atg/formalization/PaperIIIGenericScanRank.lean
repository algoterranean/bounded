import PaperIIICNClosedGuard
import PaperIRankFormula

namespace ATGPaperIIIGenericScanRank
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod

noncomputable def finiteWord (M : Model) (W : M.Str) (n : Nat) : List Bool := by
  classical
  exact (List.range n).map fun j=>decide (M.bit (nv M j) W)

theorem finiteWord_length (M : Model) (W : M.Str) (n : Nat) : (finiteWord M W n).length=n := by
  simp [finiteWord]

theorem finiteWord_bit (M : Model) (W : M.Str) (n j : Nat) (hj : j<n) :
    bitAt (finiteWord M W n) j ↔ M.bit (nv M j) W := by
  classical
  simp [finiteWord,bitAt,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj]

theorem rect_bound (i j Q b : Nat) (hi : i<Q) (hj : j<b) : i*b+j<Q*b := by
  calc
    i*b+j<i*b+b := by omega
    _=(i+1)*b := by rw [Nat.add_mul,Nat.one_mul]
    _≤Q*b := Nat.mul_le_mul_right _ (by omega)

theorem rank_model_bits (M : Model) (HV : Satisfies M V0.Axiom) (q : Nat) (W : M.Str)
    (H : Eval M (pairEnv (nv M q) (nv M (width q))) (fun _=>W) rankFormula) :
    ∀ i<q+2,∀ j<width q,
      M.bit (nv M (i*width q+j)) W ↔ bitAt (beBits (width q) i) j := by
  let b := width q
  let F := basic_facts M HV (fun _=>W)
  let Z := finiteWord M W ((q+2)*b)
  have hb : 0<b := by unfold b width; omega
  have hLocal : RankLocal q b Z := by
    simp only [rankFormula,rankAddr,all,existsN,free,len,le,lt,bit,PaperI.NativeFormula.and,imp,
      PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,Eval,evalTerm,push,pairEnv,Nat.one_ne_zero,if_true,if_false] at H
    obtain ⟨hLen,hb1,hzero,hlast,hstep⟩ := H
    have hlast' : M.bit (nv M ((q+1)*b)) W := by
      change M.bit (M.add (M.mul (suc M (nv M q)) (nv M b)) M.zero) W at hlast
      rw [F.B3,← nv_suc,nv_mul F] at hlast
      exact hlast
    refine ⟨by rw [finiteWord_length]; exact Nat.le_refl _,hb,?_,(finiteWord_bit _ _ _ _ (by simpa using rect_bound (q+1) 0 (q+2) b (by omega) hb)).mpr hlast',?_⟩
    · intro j hj hbit
      have hj' : j<(q+2)*b := by simpa using rect_bound 0 j (q+2) b (by omega) hj
      have hjm := nv_strict F j b hj
      exact hzero (nv M j) hjm.1 hjm ((finiteWord_bit _ _ _ _ hj').mp hbit)
    · intro i hi
      have him := nv_strict F i (q+1) hi
      obtain ⟨p,hp,hps,h0,h1,hpre,hpost⟩ := hstep (nv M i) him.1 him
      obtain ⟨P,hP,he⟩ := numeral_strict_exhaust F p b hps
      subst p
      have hbit (i j : Nat) (hi : i<q+2) (hj : j<b) :
          bitAt Z (i*b+j) ↔ M.bit (M.add (M.mul (nv M i) (nv M b)) (nv M j)) W := by
        rw [nv_mul F,nv_add F]
        exact finiteWord_bit _ _ _ _ (rect_bound i j (q+2) b hi hj)
      refine ⟨P,hP,?_,?_,?_,?_⟩
      · intro H0
        exact h0 ((hbit i P (by omega) hP).mp H0)
      · exact (hbit (i+1) P (by omega) hP).mpr h1
      · intro j hj
        have hjb : j<b := by omega
        have hjm := nv_strict F j P hj
        have h := hpre (nv M j) (nv_le F _ _ (by omega)) hjm
        rw [hbit i j (by omega) hjb,hbit (i+1) j (by omega) hjb]
        exact ⟨h.1,h.2⟩
      · intro j hj hjb
        have h := hpost (nv M j) (nv_le F _ _ (by omega)) ⟨nv_strict F P j hj,nv_strict F j b hjb⟩
        exact ⟨(hbit i j (by omega) hjb).mpr h.1,
          fun H' => h.2 ((hbit (i+1) j (by omega) hjb).mp H')⟩
  have hrFormula := (rankFormula_semantics q b Z).mpr hLocal
  obtain ⟨R,hR,hrank⟩ := (rankFormula_exact q b Z).mp hrFormula
  intro i hi j hj
  have hRow := hrank.2.1 i hi
  have heRow : R.getD i []=beBits b i := by
    apply beValue_injective
    · rw [hRow.1,beBits_length]
    · rw [hRow.2,beBits_value _ _]
      exact Nat.lt_of_le_of_lt (by omega : i≤q+1) (width_bound q)
  have hread := rankPrefix_read hR hi hj
  change Z.getD (i*b+j) false=(R.getD i []).getD j false at hread
  rw [heRow] at hread
  have hz := finiteWord_bit M W ((q+2)*b) (i*b+j) (rect_bound i j _ _ hi hj)
  unfold bitAt at hz ⊢
  rw [hread] at hz
  exact hz.symm

end ATGPaperIIIGenericScanRank
#print axioms ATGPaperIIIGenericScanRank.finiteWord_length
#print axioms ATGPaperIIIGenericScanRank.finiteWord_bit
#print axioms ATGPaperIIIGenericScanRank.rect_bound
#print axioms ATGPaperIIIGenericScanRank.rank_model_bits
