import ClockPad3494
namespace G3494
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixInternal PaperI.ActualDecisionSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 3000000

-- Bounded least hitting row in an actual represented clock.
def noHitPrefix : Formula :=
  .allLE (.var 0) (.not (.bit (.add (.mul (.var 0) (.add (.var 2) .one)) (.var 2)) 0))

theorem noHit_exact (M:Model)(t i:M.Num)(W:M.Str):
    Eval M (push i (fun _=>t)) (fun _=>W) noHitPrefix↔
      ∀j,M.le j i→¬CBit M t W j t:=by rfl

theorem firstHit (M:Model)(HV:Satisfies M V0.Axiom)(t d:M.Num)(W:M.Str)(hh:CBit M t W d t):
    ∃i,M.le i d∧CBit M t W i t∧∀j,strict M j i→¬CBit M t W j t:=by
  classical
  let ss:SEnv M:=fun _=>W
  let F:=basic_facts M HV ss
  by_contra he
  have hp (i:M.Num)(hi:M.le i d)(hb:CBit M t W i t):
      ∃j,strict M j i∧CBit M t W j t:=by
    by_contra hn
    apply he
    exact ⟨i,hi,hb,fun j hj h=>hn ⟨j,hj,h⟩⟩
  have h0:Eval M (push M.zero (fun _=>t)) ss noHitPrefix:=(noHit_exact M t M.zero W).mpr (by
    intro j hj hb
    have hj0:=F.B7 _ _ hj (F.B9 _)
    subst j
    obtain ⟨k,hk,_⟩:=hp M.zero (F.B9 _) hb
    exact hk.2 (F.B7 _ _ hk.1 (F.B9 _)))
  have hs (i:M.Num)(hi:strict M i d)(h:Eval M (push i (fun _=>t)) ss noHitPrefix):
      Eval M (push (suc M i) (fun _=>t)) ss noHitPrefix:=by
    apply (noHit_exact M t (suc M i) W).mpr
    intro j hj hb
    rcases (le_suc_split F j i).mp hj with hle|heq
    · exact (noHit_exact M t i W).mp h j hle hb
    · subst j
      obtain ⟨k,hk,hkbit⟩:=hp (suc M i) (suc_le_of_strict F _ _ hi) hb
      exact (noHit_exact M t i W).mp h k ((F.B11 _ _).mpr hk) hkbit
  exact (noHit_exact M t d W).mp
    (bounded_induction F HV noHitPrefix (fun _=>t) ss d h0 hs) d (le_refl F _) hh

theorem crop_to_hit (M:Model)(HV:Satisfies M V0.Axiom)(b t d i:M.Num)(W:M.Str)
    (h:ClockRect M b t d W)(hi:M.le i d)(hb:CBit M t W i t):
    ∃Z:M.Str,ClockRect M b t i Z ∧
      ∀j,M.le j i→∀k,M.le k t→(CBit M t Z j k↔CBit M t W j k):=by
  let ss:SEnv M:=fun _=>W
  let F:=basic_facts M HV ss
  let A:=carea M t i
  have hpos:strict M M.zero (suc M A):=(F.B11 _ _).mp (F.B9 _)
  obtain ⟨Z,hZ,hbits⟩:=trace_projection_v0 M HV W (suc M A) hpos A rfl
  have hmarker:M.bit A Z:=(hbits A ((F.B11 _ _).mp (le_refl F _))).mpr (Or.inl rfl)
  have same (j k:M.Num)(hj:M.le j i)(hk:M.le k t):CBit M t Z j k↔CBit M t W j k:=by
    have ha:strict M (caddr M t j k) A:=
      rect_inside_general F HV ss j i k (suc M t) hj ((F.B11 _ _).mp hk)
    change M.bit (caddr M t j k) Z↔M.bit (caddr M t j k) W
    rw [hbits _ (strict_le_trans F HV ss _ _ _ ha (le_suc F _ _ (le_refl F _)))]
    simp [ha.2]
  obtain ⟨_,_,ht,hstart,_,hrows,hstep⟩:=h
  refine ⟨Z,⟨hZ,hmarker,ht,(same _ _ (F.B9 _) ht).mpr hstart,
    (same _ _ (le_refl F _) (le_refl F _)).mpr hb,?_,?_⟩,fun j hj k hk=>same j k hj hk⟩
  · intro j hj
    obtain ⟨v,hv,hr⟩:=hrows j (le_trans F HV ss _ _ _ hj hi)
    exact ⟨v,hv,fun k hk=>(same j k hj hk).trans (hr k hk)⟩
  · intro j hj hlt u hu v hv hbu hbv
    exact hstep j (le_trans F HV ss _ _ _ hj hi) (strict_le_trans F HV ss _ _ _ hlt hi)
      u hu v hv ((same j u hj hu).mp hbu)
      ((same (suc M j) v (suc_le_of_strict F _ _ hlt) hv).mp hbv)

theorem minimal_clock (M:Model)(HV:Satisfies M V0.Axiom)(b t d:M.Num)(W:M.Str)
    (h:ClockRect M b t d W):
    ∃i,M.le i d∧∃Z:M.Str,ClockRect M b t i Z∧∀j,strict M j i→¬CBit M t Z j t:=by
  obtain ⟨i,hi,hit,hmin⟩:=firstHit M HV t d W h.2.2.2.2.1
  obtain ⟨Z,hZ,hs⟩:=crop_to_hit M HV b t d i W h hi hit
  exact ⟨i,hi,Z,hZ,fun j hj hz=>hmin j hj ((hs j hj.1 t (le_refl (basic_facts M HV (fun _=>W)) _)).mp hz)⟩

#print axioms noHit_exact
#print axioms firstHit
#print axioms crop_to_hit
#print axioms minimal_clock
end G3494
