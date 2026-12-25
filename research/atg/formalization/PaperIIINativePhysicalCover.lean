import PaperIIINativePhysicalLayout

namespace ATGPaperIIINativePhysicalCover
set_option linter.unusedSectionVars false
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativePhysicalLayout

variable {M : Model} (BF : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include BF HV s

theorem located_tag (L : List M.Num) (x : M.Num) (k : Nat) (v : M.Num)
    (h : Located M L x k v) : k<L.length := by
  induction L generalizing x k with
  | nil=>exact False.elim h
  | cons a as ih=>
    cases k with
    | zero=>simp
    | succ k=>obtain ⟨y,_,hy⟩ := h; have H:=ih y k hy; simp; omega

theorem divmod_quotient_bound (x y k q r : M.Num) (h : QRM M x y q r)
    (hx : strict M x (M.mul y k)) : strict M q k := by
  classical
  by_cases hq : strict M q k
  · exact hq
  · have hk : M.le k q := by
      rcases BF.B10 k q with h|h
      · exact h
      · exact Classical.byContradiction (fun he=>hq ⟨h,fun eq=>he (eq ▸ le_refl BF _)⟩)
    have hm := mul_mono_left BF HV s k q y hk
    have hxl : M.le (M.mul y q) x := h.1.symm ▸ BF.B8 _ _
    exact False.elim (hx.2 (BF.B7 _ _ hx.1 (le_trans BF HV s _ _ _ hm hxl)))

theorem parse_head_inner (T v : M.Num) (hv : strict M v (M.mul (nv M 2) (suc M T))) :
    ∃ j h,M.le j M.one ∧ M.le h T ∧ v=M.add (M.mul j (suc M T)) h := by
  have ht : strict M M.zero (suc M T) := ⟨BF.B9 _,(BF.B1 _).symm⟩
  obtain ⟨j,_,h,_,H⟩ := divmod_total BF HV s v (suc M T) ht
  have hv' := hv
  rw [mul_comm BF HV s] at hv'
  have hj := divmod_quotient_bound BF HV s _ _ _ _ _ H hv'
  have hj' : M.le j M.one := by
    rw [← nv_one BF HV s]
    exact (BF.B11 _ _).mpr hj
  refine ⟨j,h,hj',(BF.B11 _ _).mpr H.2,?_⟩
  rw [mul_comm BF HV s]
  exact H.1

theorem parse_cell_inner (T v : M.Num) (hv : strict M v (M.mul (nv M 4) (suc M T))) :
    ∃ j h b,M.le j M.one ∧ M.le h T ∧ M.le b M.one ∧
      v=M.add (M.mul (nv M 2) (M.add (M.mul j (suc M T)) h)) b := by
  obtain ⟨u,_,b,_,H⟩ := divmod_total BF HV s v (nv M 2) (nv_strict BF 0 2 (by decide))
  have hv' : strict M v (M.mul (nv M 2) (M.mul (nv M 2) (suc M T))) := by
    rw [← mul_assoc BF HV s,nv_mul BF]; exact hv
  have hu := divmod_quotient_bound BF HV s _ _ _ _ _ H hv'
  obtain ⟨j,h,hj,hh,hu'⟩ := parse_head_inner BF HV s T u hu
  have hb : M.le b M.one := by rw [← nv_one BF HV s]; exact (BF.B11 _ _).mpr H.2
  exact ⟨j,h,b,hj,hh,hb,H.1.trans (by rw [hu'])⟩

theorem field_cover (q n T x : M.Num) (hx : strict M x (rowSizeM M q n T)) :
    ∃ f,Well M q n T f ∧ addr M q n T f=x := by
  rw [← segments_size BF HV s] at hx
  obtain ⟨k,v,h⟩ := located_complete BF HV s _ _ hx
  have hk:=located_tag BF HV s _ _ _ _ h
  change k<6 at hk
  have hh : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨rfl,hv⟩ := h
    rw [width_suc BF HV s] at hv
    exact ⟨.state x,(BF.B11 _ _).mpr hv,rfl⟩
  · obtain ⟨u,he,rfl,hv⟩ := h
    rw [width_suc BF HV s] at hv
    exact ⟨.input u,(BF.B11 _ _).mpr hv,he.symm⟩
  · obtain ⟨u,he,u',he',rfl,hv⟩ := h
    obtain ⟨j,h,hj,hh,e⟩ := parse_head_inner BF HV s T u' hv
    refine ⟨.head j h,⟨hj,hh⟩,?_⟩
    rw [he,he',e]
    unfold addr headCol headBaseM
    exact add_assoc BF HV s _ _ _
  · obtain ⟨u,he,u',he',u'',he'',rfl,hv⟩ := h
    obtain ⟨j,h,b,hj,hh,hb,e⟩ := parse_cell_inner BF HV s T u'' hv
    refine ⟨.cell j h b,⟨hj,hh,hb⟩,?_⟩
    rw [he,he',he'',e]
    simp only [addr,cellCol,cellBaseM,headBaseM,add_assoc BF HV s]
  · obtain ⟨u,he,u',he',u'',he'',u''',he''',rfl,hv⟩ := h
    refine ⟨.outLen u''',(BF.B11 _ _).mpr hv,?_⟩
    rw [he,he',he'',he''']
    simp only [addr,outLenCol,outBaseM,cellBaseM,headBaseM,add_assoc BF HV s]
  · obtain ⟨u,he,u',he',u'',he'',u''',he''',u'''',he'''',rfl,hv⟩ := h
    refine ⟨.outBit u'''',(BF.B11 _ _).mpr hv,?_⟩
    rw [he,he',he'',he''',he'''']
    simp only [addr,outBitCol,outBaseM,cellBaseM,headBaseM,add_assoc BF HV s]

end ATGPaperIIINativePhysicalCover
#print axioms ATGPaperIIINativePhysicalCover.located_tag
#print axioms ATGPaperIIINativePhysicalCover.divmod_quotient_bound
#print axioms ATGPaperIIINativePhysicalCover.parse_head_inner
#print axioms ATGPaperIIINativePhysicalCover.parse_cell_inner
#print axioms ATGPaperIIINativePhysicalCover.field_cover
