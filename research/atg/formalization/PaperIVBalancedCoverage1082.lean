import PaperIVBalancedEmitExact1081

/-! Actual rectangle coverage in EVERY bare V0 model. Bounded induction
constructs quotient/remainder for a bounded rectangular address, avoiding
a hidden unproved division or coverage closure premise. -/
namespace ATG.PaperIVBalanced1082
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1081 PaperIVBalanced1079

def coverageFormula (m d u : E) : Formula :=
  (existsN m fun i=>and (lt i m) (existsN d fun j=>and (lt j d) (eq u (add (mul i d) j)))) 0

theorem rectangle_coverage (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (m d h : M.Num) (hd : d≠M.zero) (hh : strict M h (M.mul m d)) :
    ∃ i,strict M i m ∧ ∃ j,strict M j d ∧ h=M.add (M.mul i d) j := by
  let F:=basic_facts M HV s
  let n : NEnv M := fun x=>if x=0 then m else d
  let p:=coverageFormula (free 1) (free 2) (free 0)
  have sem (u : M.Num) : Eval M (push u n) s p ↔
      ∃ i,strict M i m ∧ ∃ j,strict M j d ∧ u=M.add (M.mul i d) j := by
    simp [p,coverageFormula,existsN,free,lt,eq,PaperI.NativeFormula.and,mul,add,Eval,evalTerm,push,n,strict,←and_assoc]
  have hm : strict M M.zero m := by
    refine ⟨F.B9 _,?_⟩
    intro hz
    rw [←hz,zero_mul F HV s] at hh
    exact hh.2 (F.B7 _ _ hh.1 (F.B9 h))
  have hd' : strict M M.zero d:=⟨F.B9 _,hd.symm⟩
  apply (sem h).mp
  apply bounded_induction F HV p n s h
  · apply (sem _).mpr
    exact ⟨M.zero,hm,M.zero,hd',by rw [zero_mul F HV s,F.B3]⟩
  · intro t ht hprev
    obtain ⟨i,hi,j,hj,hv⟩:=(sem t).mp hprev
    apply (sem _).mpr
    have hjd := suc_le_of_strict F _ _ hj
    by_cases he : suc M j=d
    · have hs : M.le (suc M t) h:=suc_le_of_strict F _ _ ht
      have hbound : strict M (suc M t) (M.mul m d):=le_strict_trans F HV s _ _ _ hs hh
      have hstep : suc M t=M.mul (suc M i) d := by
        unfold suc
        rw [hv,add_assoc F HV s]
        change M.add (M.mul i d) (suc M j)=_
        rw [he]
        exact (suc_mul F HV s i d).symm
      have his : strict M (suc M i) m := by
        refine ⟨suc_le_of_strict F _ _ hi,?_⟩
        intro he'
        exact hbound.2 (hstep.trans (congrArg (fun x=>M.mul x d) he'))
      exact ⟨suc M i,his,M.zero,hd',by rw [F.B3,hstep]⟩
    · exact ⟨i,hi,suc M j,⟨hjd,he⟩,by unfold suc; rw [hv,add_assoc F HV s]⟩

theorem successor_area_positive (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (r m : M.Num) :
    rectAreaM M r m≠M.zero := by
  let F:=basic_facts M HV s
  have hpos : strict M M.zero (suc M r):=⟨F.B9 _,(F.B1 r).symm⟩
  have h:=rect_inside_general F HV s M.zero m M.zero (suc M r) (F.B9 _) hpos
  rw [zero_mul F HV s,F.B3] at h
  exact h.2.symm

theorem emitted_row_coverage (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k : M.Num) (hk : strict M k (outRowsM M r m)) :
    strict M k m ∨ ∃ a,strict M a m ∧ ∃ b,M.le b r ∧ k=M.add m (rectPosM M r a b) := by
  let F:=basic_facts M HV s
  by_cases hlt : strict M k m
  · exact Or.inl hlt
  · have hkm : M.le m k := by
      rcases F.B10 k m with h|h
      · have he : k=m:=by
          by_cases hz : k=m
          · exact hz
          · exact False.elim (hlt ⟨h,hz⟩)
        rw [he]; exact le_refl F _
      · exact h
    obtain ⟨c,hc⟩ := (le_difference F HV s _ _).mp hkm
    have hbound : strict M c (M.mul m (suc M r)) := by
      apply strict_cancel_add_left F HV s m
      change strict M (M.add m c) (outRowsM M r m)
      rwa [hc]
    obtain ⟨a,ha,b,hb,he⟩:=rectangle_coverage M HV s m (suc M r) c (F.B1 r) hbound
    exact Or.inr ⟨a,ha,b,(F.B11 b r).mpr hb,by rw [←hc,he]; rfl⟩

theorem emitted_coordinate_coverage (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m i : M.Num) (hi : strict M i (rectAreaM M r m)) :
    ∃ a,M.le a m ∧ ∃ b,M.le b r ∧ i=rectPosM M r a b := by
  let F:=basic_facts M HV s
  obtain ⟨a,ha,b,hb,he⟩:=rectangle_coverage M HV s (suc M m) (suc M r) i (F.B1 r) hi
  exact ⟨a,(F.B11 a m).mpr ha,b,(F.B11 b r).mpr hb,he⟩

theorem emitted_dimensions (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m : M.Num) : ∃ r',suc M r'=rectAreaM M r m := by
  let F:=basic_facts M HV s
  obtain ⟨r',hr,he⟩:=F.B12 (rectAreaM M r m) (successor_area_positive M HV s r m)
  exact ⟨r',he⟩
end ATG.PaperIVBalanced1082
