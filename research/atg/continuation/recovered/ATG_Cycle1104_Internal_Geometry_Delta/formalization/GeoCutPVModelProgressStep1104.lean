import GeoCutPVModelProgress1104

/-! Exact single-stage incident subsequence counter: one increment on an
incident position (including the zero diagonal), and no increment otherwise. -/
namespace ATG.GeoCutPVModelProgressStep1104
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelCompareClosed1102 ATG.GeoCutPVModelBool1101
open ATG.GeoCutPVModelDivision1102 ATG.GeoCutPVModelDigits1103 ATG.GeoCutPVModelForall1102
open ATG.GeoCutPVModelProgress1104
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem progress_left_hitM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n v r:M.Carrier)
    (hr:ltM M r v):progressCoordM M n v r v=r:=by
  unfold progressCoordM;rw [if_pos hr,if_neg (fun e:ltM M v v=>e.2 rfl)]

theorem progress_row_hitM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(n v c:M.Carrier)
    (hc:M.le v c):progressCoordM M n v v c=c:=by
  unfold progressCoordM;rw [if_neg (fun e:ltM M v v=>e.2 rfl),if_pos rfl,if_pos hc]

theorem progress_hit_boundM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n v r c:M.Carrier)
    (hv:ltM M v n)(hc:ltM M c n)(hh:hitM M v r c):ltM M (progressCoordM M n v r c) n:=by
  rcases hh with ⟨hr,rfl⟩|⟨rfl,hle⟩
  · rw [progress_left_hitM M h hi hb _ _ _ hr];exact lt_le_transM M h hi hb hr hv.1
  · rw [progress_row_hitM M h hi _ _ _ hle];exact hc

theorem progress_new_row_belowM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n v r:M.Carrier)
    (hr:ltM M r v):progressCoordM M n v (succM M r) (zeroM M)=succM M r:=by
  have hrv: M.le (succM M r) v:=(succ_leM M h _ _).mpr hr
  have hz:¬ltM M v (zeroM M):=fun e=>e.2 (le_zero_eq M h hi _ e.1)
  unfold progressCoordM
  by_cases he:succM M r=v
  · rw [if_neg (fun hh=>hh.2 he),if_pos he]
    have hnv:¬M.le v (zeroM M):=fun e=>succ_ne_zero M h r (he.trans (le_zero_eq M h hi _ e))
    rw [if_neg hnv,he]
  · rw [if_pos ⟨hrv,he⟩,if_neg hz]

theorem progress_noncarryM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n v r c:M.Carrier):
    progressCoordM M n v r (succM M c)=if hitM M v r c then succM M (progressCoordM M n v r c) else progressCoordM M n v r c:=by
  rcases lt_trichotomyM M h hi r v with hr|he|hr
  · unfold progressCoordM hitM
    rw [if_pos hr]
    have hne:r≠v:=hr.2
    simp only [hr,hne,true_and,false_and,or_false,if_true]
    rcases lt_trichotomyM M h hi c v with hc|hc|hc
    · have hle:M.le (succM M c) v:=(succ_leM M h _ _).mpr hc
      rw [if_neg (fun hh=>lt_not_reverse M h hi hb hh hle),if_neg (lt_not_rev_ltM M h hi hb hc),if_neg hc.2]
    · subst c;rw [if_pos (lt_succ_self M h hi _),if_neg (fun e:ltM M v v=>e.2 rfl),if_pos rfl]
    · rw [if_pos (lt_succ_upperM M h hi hb hc),if_pos hc,if_neg (Ne.symm hc.2)]
  · subst r
    unfold progressCoordM hitM
    have hf:¬ltM M v v:=fun hh=>hh.2 rfl
    simp only [hf,false_and,false_or,true_and,if_false,if_true]
    by_cases hvc:M.le v c
    · have hs:=right_mono M h hi _ _ hvc
      rw [if_pos hs,if_pos hvc,if_pos hvc]
    · have hcv:ltM M c v:=⟨(le_totalM M h hi v c).resolve_right hvc,fun he=>hvc (he ▸ le_reflM M h hi _)⟩
      have hs:M.le (succM M c) v:=(succ_leM M h _ _).mpr hcv
      rw [if_neg hvc,if_neg hvc]
      by_cases he':M.le v (succM M c)
      · rw [if_pos he',le_antisymmM M h hi hb _ _ hs he']
      · rw [if_neg he']
  · have hnot:=lt_not_rev_ltM M h hi hb hr
    unfold progressCoordM hitM
    simp [hnot,Ne.symm hr.2]

theorem progress_carryM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n v r c:M.Carrier)
    (hv:ltM M v n)(hcarry:succM M c=n):
    progressCoordM M n v (succM M r) (zeroM M)=if hitM M v r c then succM M (progressCoordM M n v r c) else progressCoordM M n v r c:=by
  have hvc:M.le v c:=lt_succ_implies_leM M h hi hb _ _ (by rw [hcarry];exact hv)
  rcases lt_trichotomyM M h hi r v with hr|he|hr
  · rw [progress_new_row_belowM M h hi hb _ _ _ hr]
    unfold hitM progressCoordM
    simp only [hr,hr.2,true_and,false_and,or_false,if_true]
    by_cases he:c=v
    · subst c;rw [if_pos rfl,if_neg (fun e:ltM M v v=>e.2 rfl)]
    · rw [if_neg he,if_pos ⟨hvc,Ne.symm he⟩]
  · subst r
    have hlt:=lt_succ_self M h hi v
    unfold progressCoordM hitM
    simp only [lt_not_rev_ltM M h hi hb hlt,Ne.symm hlt.2,if_false]
    have hf:¬ltM M v v:=fun hh=>hh.2 rfl
    simp only [hf,false_and,false_or,true_and,if_true,if_false,hvc]
    exact hcarry.symm
  · have hs:=lt_succ_upperM M h hi hb hr
    unfold progressCoordM hitM
    simp [lt_not_rev_ltM M h hi hb hs,Ne.symm hs.2,lt_not_rev_ltM M h hi hb hr,Ne.symm hr.2]

theorem progress_stepM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)(n v k:M.Carrier)(hv:ltM M v n):
    progressM M n v (succM M k)=
      if hitM M v (divM M k n) (modM M k n) then succM M (progressM M n v k) else progressM M n v k:=by
  have hn:n≠zeroM M:=fun he=>by rw [he] at hv;exact hv.2 (le_zero_eq M h hi _ hv.1)
  have hh:=divmod_successorM M h hi hb k n hn
  change (if succM M (modM M k n)=n then _ else _) at hh
  unfold progressM
  by_cases H:succM M (modM M k n)=n
  · rw [if_pos H] at hh;rw [hh.1,hh.2]
    exact progress_carryM M h hi hb _ _ _ _ hv H
  · rw [if_neg H] at hh;rw [hh.1,hh.2]
    exact progress_noncarryM M h hi hb _ _ _ _

#print axioms progress_hit_boundM
#print axioms progress_stepM
end
end ATG.GeoCutPVModelProgressStep1104
