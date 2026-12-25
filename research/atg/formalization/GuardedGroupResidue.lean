import GuardedShiftSubstitution
import GuardedVerifiedErasure

/-! Actual final native MOD prefix bit and packed group residue. -/
namespace ATG.GuardedOrbitCover
open ATG.ResidueCharacterApprox ATG.CanonicalStrings ATG.NonstandardStrings
open ATGPaperIIIModSyntax ATGPaperIIIModTheory BigOperators
noncomputable section

theorem actual_final_residue (m r a : Nat) (ha : a<m) (X Z : List Bool)
    (H : ModLocal m r (trim X) Z) :
    rawBit (r*m+a) Z ↔ weight (ATGPaperIIIModSyntax.inputBits X r)%m=a := by
  classical
  obtain ⟨P,hP⟩ := modLocal_prefix_exact H
  have he := hP (Fin.last r) a ha
  change rawBit (r*m+a) Z ↔ _ at he
  rw [he,ATG.MixedPortfolioLower.prefix_sum]
  simp only [Fin.val_last]
  have hs : (∑ i ∈ Finset.range r, if h:i<r then ATGPaperIIITrace.bitNat
      (ATGPaperIIIModSyntax.inputBits (trim X) r ⟨i,h⟩) else 0) =
      weight (ATGPaperIIIModSyntax.inputBits X r) := by
    rw [←Fin.sum_univ_eq_sum_range]
    simp only [Fin.isLt,dif_pos]
    unfold weight
    calc
      _ = ∑ i : Fin r,if ATGPaperIIIModSyntax.inputBits X r i=true then (1:Nat) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hb : ATGPaperIIIModSyntax.inputBits (trim X) r i =
            ATGPaperIIIModSyntax.inputBits X r i := by
          apply Bool.eq_iff_iff.mpr
          exact trim_bit X i.val
        rw [hb]
        cases ATGPaperIIIModSyntax.inputBits X r i <;> rfl
      _ = _ := by simpa using (Finset.sum_boole (R:=Nat) (fun i : Fin r=>ATGPaperIIIModSyntax.inputBits X r i=true) Finset.univ)
  rw [hs]

theorem count_ofFn_weight {N : Nat} (x : Fin N→Bool) :
    (List.ofFn x).count true=weight x := by
  classical
  induction N with
  | zero => simp [weight]
  | succ N ih =>
    rw [List.ofFn_succ,List.count_cons,ih]
    unfold weight
    simp only [Finset.card_filter]
    rw [Fin.sum_univ_succ]
    cases h:x 0 <;> simp [h] <;> omega

theorem inputBits_count (X : List Bool) :
    weight (ATGPaperIIIModSyntax.inputBits X X.length)=X.count true := by
  rw [←count_ofFn_weight]
  have he : List.ofFn (ATGPaperIIIModSyntax.inputBits X X.length)=X := by
    apply List.ext_get
    · simp
    · intro i hi hj
      simp [ATGPaperIIIModSyntax.inputBits,List.getD_eq_getElem?_getD,hj]
  rw [he]

theorem checked_group_residue {q N : Nat} [NeZero q] (x : Fin N→ZMod q)
    (Z : List Bool) (a : ZMod q)
    (H : ModLocal q (N*(q-1)) (trim (groupBits x)) Z) :
    rawBit ((N*(q-1))*q+a.val) Z ↔ (∑ i,x i)=a := by
  have h := actual_final_residue q (N*(q-1)) a.val (ZMod.val_lt a) (groupBits x) Z H
  have hw := inputBits_count (groupBits x)
  rw [groupBits_length] at hw
  rw [h,hw]
  have hr := groupBits_residue q N x
  constructor
  · intro ha
    rw [←hr]
    apply ZMod.val_injective
    simpa [ZMod.val_natCast] using ha
  · intro ha
    have he : ((groupBits x).count true : ZMod q)=a := hr.trans ha
    have hval := congrArg ZMod.val he
    simpa [ZMod.val_natCast] using hval

#print axioms actual_final_residue
#print axioms count_ofFn_weight
#print axioms inputBits_count
#print axioms checked_group_residue
end
end ATG.GuardedOrbitCover
