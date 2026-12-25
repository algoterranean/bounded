import PaperIIIActualMixedCut
import GuardedMixedClauses
import GuardedCrossedMeet
import LiteralContextComplete

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms ATG.PaperIIICatalan
open ATGPaperIIIInterpreterSchedule
noncomputable section

/-- All actual B-source theorems coincide with those of the closed
    separately-fixed source. This promotes the compact and propositional
    results proved for closed safe syntax to the manuscript's original B
    axioms, through exact literal completeness. -/
theorem mixedCut_models_closed (M:Model) (p q:Nat) (s t b:ℝ) :
    Satisfies M (mixedCut p q s t b) ↔ Satisfies M (closedTwoPrime p q s t b) :=
  (mixedCut_models_iff M p q s t b).trans (closedSeed_models_iff M _).symm

theorem mixedCut_closed_provable (p q:Nat) (s t b:ℝ) (z:FullFormula) :
    Provable (mixedCut p q s t b) z ↔ Provable (closedTwoPrime p q s t b) z :=
  actual_theory_equivalence (fun M=>mixedCut_models_closed M p q s t b) z

theorem mixedCut_crossed_meet (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t S T b:ℝ} (hs:0≤s) (ht:0≤t) (hS:s<S) (hT:t<T)
    (hS1:S≤1) (hT1:T≤1) (hbs:b≤s) (hbt:b≤t) :
    ∃ z:FullFormula,fullScoped 0 0 z ∧
      Provable (mixedCut p q S t b) z ∧ Provable (mixedCut p q s T b) z ∧
      ¬Provable (mixedCut p q s t b) z := by
  obtain ⟨z,hcl,hp,hq,hn⟩:=crossed_closed_meet_strict p q hpq hs ht hS hT hS1 hT1 hbs hbt
  exact ⟨z,hcl,(mixedCut_closed_provable p q S t b z).mpr hp,
    (mixedCut_closed_provable p q s T b z).mpr hq,
    fun h=>hn ((mixedCut_closed_provable p q s t b z).mp h)⟩

/-- Baseline shrink is separate from coordinate monotonicity. All finitely
    used base fixed-machine formulas are strictly below both cutoffs; we can
    place them at the smaller of two chosen strict lower source cuts. -/
theorem closedTwoPrime_into_min (p q:Nat) {s t S T b:ℝ}
    (hs:s≤S) (ht:t≤T) (hb:b≤min S T) :
    ∀ z,closedTwoPrime p q s t b z→closedTwoPrime p q S T (min S T) z := by
  rintro z ⟨w,hw,rfl⟩
  refine ⟨w,?_,rfl⟩
  rcases hw with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,E,C,ha,hd,had,hr,hcode,rfl⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl ⟨a,d,k,ha,hd,had,hr.trans_le hs,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,hr.trans_le ht,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,hr.trans_le hb,hcode,rfl⟩))

theorem mixed_singleton_shrink (p q:Nat) {s t b:ℝ}
    (hs:0<s) (ht:0<t) (hbs:b≤s) (hbt:b≤t)
    (z:FullFormula) (hz:closedTwoPrime p q s t b z) :
    ∃ S T:ℝ,0<S ∧ 0<T ∧ S<s ∧ T<t ∧ closedTwoPrime p q S T (min S T) z := by
  rcases hz with ⟨w,hw,rfl⟩
  rcases hw with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩
  · exact ⟨s/2,t/2,by linarith,by linarith,by linarith,by linarith,⟨_,Or.inl hv,rfl⟩⟩
  · have hr:=rate_pos ha hd
    exact ⟨(rate a d+s)/2,t/2,by linarith,by linarith,by linarith,by linarith,
      ⟨_,Or.inr (Or.inl ⟨a,d,k,ha,hd,had,by linarith,rfl⟩),rfl⟩⟩
  · have hr:=rate_pos ha hd
    exact ⟨s/2,(rate a d+t)/2,by linarith,by linarith,by linarith,by linarith,
      ⟨_,Or.inr (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,by linarith,rfl⟩)),rfl⟩⟩
  · have hr:=rate_pos ha hd
    have hsrate:=h.trans_le hbs
    have htrate:=h.trans_le hbt
    refine ⟨(rate a d+s)/2,(rate a d+t)/2,by linarith,by linarith,by linarith,by linarith,?_⟩
    exact ⟨_,Or.inr (Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,lt_min (by linarith) (by linarith),hcode,rfl⟩)),rfl⟩

theorem mixed_finite_support_shrink (p q:Nat) {s t b:ℝ}
    (hs:0<s) (ht:0<t) (hbs:b≤s) (hbt:b≤t)
    (L:List FullFormula) (hL:∀ z∈L,closedTwoPrime p q s t b z) :
    ∃ S T:ℝ,0<S ∧ 0<T ∧ S<s ∧ T<t ∧ ∀ z∈L,closedTwoPrime p q S T (min S T) z := by
  induction L with
  | nil=>exact ⟨s/2,t/2,by linarith,by linarith,by linarith,by linarith,by simp⟩
  | cons z L ih=>
    obtain ⟨S,T,hS,hT,hsS,htT,hz⟩:=mixed_singleton_shrink p q hs ht hbs hbt z (hL z (by simp))
    obtain ⟨S',T',hS',hT',hsS',htT',hL'⟩:=ih (fun w hw=>hL w (by simp [hw]))
    refine ⟨max S S',max T T',hS.trans_le (le_max_left ..),hT.trans_le (le_max_left ..),
      max_lt hsS hsS',max_lt htT htT',?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact closedTwoPrime_into_min p q (le_max_left ..) (le_max_left ..)
        (min_le_min (le_max_left ..) (le_max_left ..)) _ hz
    · exact closedTwoPrime_into_min p q (le_max_right ..) (le_max_right ..)
        (min_le_min (le_max_right ..) (le_max_right ..)) _ (hL' _ hw)

theorem mixed_proof_shrink (p q:Nat) {s t b:ℝ} (hs:0<s) (ht:0<t) (hbs:b≤s) (hbt:b≤t)
    (z:FullFormula) (hz:Provable (closedTwoPrime p q s t b) z) :
    ∃ S T:ℝ,0<S ∧ 0<T ∧ S<s ∧ T<t ∧ Provable (closedTwoPrime p q S T (min S T)) z := by
  obtain ⟨L,hL,hD⟩:=derives_finite_support hz
  obtain ⟨S,T,hS,hT,hsS,htT,hL'⟩:=mixed_finite_support_shrink p q hs ht hbs hbt L hL
  exact ⟨S,T,hS,hT,hsS,htT,derives_mono hL' hD⟩

/-- The joint disjunctive modular spectrum of the actual B source at
    arbitrary admissible positive baseline, even when a rational probe
    equals a strict coordinate cut. One common hull refutes all targets
    in the finite proof, not independent countermodels. -/
theorem mixedCut_clause_exact (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t b:ℝ} (hs:0<s) (ht:0<t) (hs1:s≤1) (ht1:t≤1)
    (hbs:b≤s) (hbt:b≤t) (L:List SideProbe) :
    Provable (mixedCut p q s t b) (disjunction (L.map (sideGrant p q))) ↔
      ∃ z∈L,sideAdmitted s t z := by
  rw [mixedCut_closed_provable]
  classical
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨S,T,hS,hT,hsS,htT,hD⟩:=mixed_proof_shrink p q hs ht hbs hbt _ h
    obtain ⟨M,hM,⟨w⟩,hP,hQ⟩:=twoPrime_joint_upper_band p q hpq
      hS.le hT.le (min_le_left S T) (min_le_right S T) hsS htT hs1 ht1
    have htrue:=sound hD M hM (fun _=>M.zero) (fun _=>w) (by simp [ContextHolds])
    obtain ⟨z,hz,hz'⟩:=(disjunction_holds M (fun _=>M.zero) (fun _=>w) _).mp htrue
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
    rcases a with ⟨side,z⟩
    cases side
    · have hge:s≤z.rate := by
        have hab:=hbad (false,z) ha
        exact le_of_not_gt hab
      exact hP z.k z.a z.d z.pos z.den_pos z.proper hge _ _ hz'
    · have hge:t≤z.rate := by
        have hab:=hbad (true,z) ha
        exact le_of_not_gt hab
      exact hQ z.k z.a z.d z.pos z.den_pos z.proper hge _ _ hz'
  · rintro ⟨z,hz,ha⟩
    exact disjunction_insert _ (List.mem_map_of_mem hz) (.axiomOf (sideGrant_ax p q s t b z ha))

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.mixedCut_models_closed
#print axioms ATGPaperIIIActualMixedCut.mixedCut_closed_provable
#print axioms ATGPaperIIIActualMixedCut.mixedCut_crossed_meet
#print axioms ATGPaperIIIActualMixedCut.closedTwoPrime_into_min
#print axioms ATGPaperIIIActualMixedCut.mixed_singleton_shrink
#print axioms ATGPaperIIIActualMixedCut.mixed_finite_support_shrink
#print axioms ATGPaperIIIActualMixedCut.mixed_proof_shrink
#print axioms ATGPaperIIIActualMixedCut.mixedCut_clause_exact
