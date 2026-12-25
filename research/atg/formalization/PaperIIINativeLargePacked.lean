import PaperIIINativeLargeHostProjection

namespace ATGPaperIIINativeLargeHostProjection
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanRank
open ATGPaperIIIGenericScanHost ATGPaperIIINativeScanFormula ATGPaperIIINativeSelector
open ATGPaperIIINativeSelectorEdge ATGPaperIIINativeInvariant ATGPaperIIINativePackedProject
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000

/-- Actual bounded comprehension into the full host layout. Static rank
    bytes are canonical, retained head coordinates precede the old head
    boundary, and only the common physical tail is shifted. -/
theorem large_packed_project (M : Model) (HV : Satisfies M V0.Axiom) (q : Nat) (ns nl T : M.Num) (Ws : M.Str) :
    ∃ Wl,M.length Wl=suc M (totalM M q nl T) ∧ M.bit (totalM M q nl T) Wl ∧
      RankBits M Wl q ∧ ∀ i,M.le i T→∀ c,strict M c (rowSizeM M (nv M q) nl T)→
        (RowRead M (nv M q) (nv M (width q)) nl T Wl i c ↔
          rowTransfer M (nv M q) (nv M (width q)) ns nl T Ws i c) := by
  let s : SEnv M:=fun _=>Ws
  let BF:=basic_facts M HV s
  let R:=nv M ((q+2)*width q)
  let L:=rowSizeM M (nv M q) nl T
  let N:=totalM M q nl T
  obtain ⟨W,hL,H⟩:=comprehension_of_satisfies M HV (largePackedBit q) (largeEnv ns nl T) s (suc M N)
  have H' (u : M.Num) (hu:strict M u (suc M N)) :
      M.bit u W ↔ u=N ∨
        Eval M (push u (largeEnv ns nl T)) s (fixedOne (trueIndices (rawRank q)) (free 0) 0) ∨
        ∃ i,M.le i T ∧ ∃ c,strict M c L ∧ u=M.add R (M.add (M.mul i L) c) ∧
          rowTransfer M (nv M q) (nv M (width q)) ns nl T Ws i c :=
    (H u hu).trans (largePackedBit_sem M BF q ns nl T u Ws)
  have hm := (H' N ((BF.B11 _ _).mp (le_refl BF _))).mpr (Or.inl rfl)
  refine ⟨W,BF.B7 _ _ hL (suc_le_of_strict BF _ _ (BF.L1 _ _ hm)),hm,?_,?_⟩
  · intro i hi j hj
    have hij := rect_bound i j (q+2) (width q) hi hj
    let k:=i*width q+j
    have hlt : strict M (nv M k) R := nv_strict BF _ _ hij
    have hN : M.le R (suc M N) := le_suc BF _ _ (BF.B8 _ _)
    have h := H' (nv M k) (strict_le_trans BF HV s _ _ _ hlt hN)
    have hRank : M.bit (nv M k) W ↔ bitAt (rawRank q) k := by
      constructor
      · intro hb
        rcases h.mp hb with he|hr|⟨t,ht,c,hc,he,_⟩
        · exact False.elim (hlt.2 (BF.B7 _ _ hlt.1 (he.symm ▸ BF.B8 _ _)))
        · rw [fixedOne_model] at hr
          obtain ⟨a,ha,he⟩ := hr
          have ea := (numeral_eq BF _ _).mp he
          subst a
          simpa [trueIndices,bitAt,rawRank_length,hij,k] using ha
        · exact False.elim (hlt.2 (BF.B7 _ _ hlt.1 (he.symm ▸ BF.B8 _ _)))
      · intro hb
        apply h.mpr; right; left
        rw [fixedOne_model]
        exact ⟨k,by simpa [trueIndices,bitAt,rawRank_length,hij,k] using hb,rfl⟩
    have hw := rankWord_bit (rankRows_ok q) (show i≤q+1 by omega) hj
    have he : (rankRows q).getD i []=beBits (width q) i := by
      simp [rankRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]
    exact hRank.trans (by unfold rawRank bitAt; rw [hw,he])
  · intro i hi c hc
    unfold RowRead baseM
    rw [rank_size_model M BF q,add_assoc BF HV s]
    let u := M.add R (M.add (M.mul i L) c)
    have hWithin := add_strict_left BF HV s _ _ R (rect_inside_general BF HV s _ _ _ _ hi hc)
    have h := H' u (strict_le_trans BF HV s _ _ _ hWithin (le_suc BF _ _ (le_refl BF _)))
    constructor
    · intro hb
      rcases h.mp hb with he|hr|⟨i',hi',c',hc',he,hBit⟩
      · exact False.elim (hWithin.2 he)
      · rw [fixedOne_model] at hr
        obtain ⟨k,hk,he⟩ := hr
        have hk' : k<(q+2)*width q := by
          unfold trueIndices at hk
          rw [List.mem_filter,List.mem_range,rawRank_length] at hk
          exact hk.1
        have hkM := nv_strict BF k _ hk'
        exact False.elim (hkM.2 (BF.B7 _ _ hkM.1 (he ▸ BF.B8 _ _)))
      · obtain ⟨ei,ec⟩ := rect_unique_general BF HV s _ _ _ _ L hc hc'
          (add_cancel_left BF HV s _ _ _ he)
        subst i' c'; exact hBit
    · intro hb
      exact h.mpr (Or.inr (Or.inr ⟨i,hi,c,hc,rfl,hb⟩))

#print axioms large_packed_project
end ATGPaperIIINativeLargeHostProjection
