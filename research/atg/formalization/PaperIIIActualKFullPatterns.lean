import PaperIIIActualKWideProbes

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
open ATGPaperIIIInterpreterStageOrder ATG.CanonicalStrings ATG.MonotoneTV0 ATG.StandardV0
noncomputable section
local instance : DecidableEq WideProbe := Classical.decEq _

def KWideCompatible (s t:ℝ) (A₁ B₁ A₂ B₂:Finset WideProbe) : Prop :=
  ((∀ y∈B₁,s≤y.rate) ∧ ∀ x∈A₁,∀ y∈B₁,x.rate<y.rate) ∧
  ((∀ y∈B₂,t≤y.rate) ∧ ∀ x∈A₂,∀ y∈B₂,x.rate<y.rate) ∧
  ∀ x∈A₂,∀ y∈B₁,x.rate<y.rate

def wideKContext (p:Nat) (A₁ B₁ A₂ B₂:Finset WideProbe) : List FullFormula :=
  A₁.toList.map (WideProbe.Hsentence p) ++
  B₁.toList.map (fun z=>.not (z.Hsentence p)) ++
  A₂.toList.map WideProbe.Bsentence ++ B₂.toList.map (fun z=>.not z.Bsentence)

theorem wideKContext_iff (M:Model) (p:Nat) (A₁ B₁ A₂ B₂:Finset WideProbe) (n:NEnv M) (ss:SEnv M) :
    ContextHolds M n ss (wideKContext p A₁ B₁ A₂ B₂) ↔
    (∀ z∈A₁,Holds M n ss (z.Hsentence p)) ∧
    (∀ z∈B₁,¬Holds M n ss (z.Hsentence p)) ∧
    (∀ z∈A₂,Holds M n ss z.Bsentence) ∧
    (∀ z∈B₂,¬Holds M n ss z.Bsentence) := by
  constructor
  · intro H
    refine ⟨?_,?_,?_,?_⟩
    · intro z hz
      exact H _ (by
        simp only [wideKContext,List.mem_append,List.mem_map,Finset.mem_toList]
        exact Or.inl (Or.inl (Or.inl ⟨z,hz,rfl⟩)))
    · intro z hz
      exact H (.not (z.Hsentence p)) (by
        simp only [wideKContext,List.mem_append,List.mem_map,Finset.mem_toList]
        exact Or.inl (Or.inl (Or.inr ⟨z,hz,rfl⟩)))
    · intro z hz
      exact H _ (by
        simp only [wideKContext,List.mem_append,List.mem_map,Finset.mem_toList]
        exact Or.inl (Or.inr ⟨z,hz,rfl⟩))
    · intro z hz
      exact H (.not z.Bsentence) (by
        simp only [wideKContext,List.mem_append,List.mem_map,Finset.mem_toList]
        exact Or.inr ⟨z,hz,rfl⟩)
  · rintro ⟨ha,hb,hc,hd⟩ f hf
    simp only [wideKContext,List.mem_append,List.mem_map,Finset.mem_toList] at hf
    rcases hf with (((⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)|⟨z,hz,rfl⟩)|⟨z,hz,rfl⟩)
    · exact ha z hz
    · exact hb z hz
    · exact hc z hz
    · exact hd z hz

theorem K_standard_model (p:Nat) (hp:0<p) (s t:ℝ) :
    Satisfies stdCanonical (actualKCut p s t) := by
  intro z hz
  rcases hz with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,ha,hd,had,h,rfl⟩
  · exact std_satisfies_V0 z hv
  · exact std_guardedNative a d _ (Nat.pow_pos hp)
  · exact TV0_models_interpreterStage stdCanonical std_satisfies_TV0 a d _ (Or.inr rfl)

theorem std_wide_H (p:Nat) (hp:0<p) (z:WideProbe) : ∀ n ss,Holds stdCanonical n ss (z.Hsentence p) :=
  close_from_all _ _ (std_guardedNative z.a z.d _ (Nat.pow_pos hp))

theorem std_wide_B (z:WideProbe) : ∀ n ss,Holds stdCanonical n ss z.Bsentence :=
  close_from_all _ _ (TV0_models_interpreterStage stdCanonical std_satisfies_TV0 z.a z.d _ (Or.inr rfl))

/-- At a strictly proper positive setting of both resource coordinates, any
    compatible finite wide sign pattern whose positive probes are proper is
    realized by one actual common hull. Negative full-scale atoms are covered
    by the strictly lower proper omission bands. -/
theorem K_wide_small_local (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {S T:ℝ} (hS:0<S) (hT:0<T) (hS1:S<1) (hT1:T<1)
    (A₁ B₁ A₂ B₂:Finset WideProbe)
    (ha:∀ x∈A₁,x.rate<1) (hc:∀ x∈A₂,x.rate<1)
    (HP:∀ y∈B₁,max S T<y.rate) (HQ:∀ y∈B₂,T<y.rate)
    (hAB:∀ x∈A₁∪A₂,∀ y∈B₁,x.rate<y.rate)
    (hCD:∀ x∈A₂,∀ y∈B₂,x.rate<y.rate) :
    ∃ M:Model.{0,0},Satisfies M (actualKCut p S T) ∧ ∃ n ss,
      ContextHolds M n ss (wideKContext p A₁ B₁ A₂ B₂) := by
  classical
  have hA:∀ x∈A₁∪A₂,x.rate<1:=by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact ha x hx
    · exact hc x hx
  obtain ⟨l,u,hl0,hl,hlu,hu,hAp,hBp⟩:=choose_wide_band (max S T) (A₁∪A₂) B₁
    (hS.le.trans (le_max_left _ _)) (max_lt hS1 hT1) hA HP hAB
  obtain ⟨m,v,hm0,hm,hmv,hv,hAq,hBq⟩:=choose_wide_band T A₂ B₂ hT.le hT1 hc HQ hCD
  obtain ⟨M,HC,⟨w⟩,hP,hQ⟩:=twoPrime_joint_upper_band p q hpq hl hm
    (min_le_left l m) (min_le_right l m) hlu hmv hu.le hv.le
  have HMC:Satisfies M (mixedCut p q l m (min l m)):=
    (mixedCut_models_closed M p q l m (min l m)).mpr HC
  have HV:Satisfies M V0.Axiom:=fun z hz=>HMC z (Or.inl hz)
  have hp:0<p:=(Fact.out : p.Prime).pos
  have hq:0<q:=(Fact.out : q.Prime).pos
  refine ⟨M,?_,fun _=>M.zero,fun _=>w,?_⟩
  · intro z hz
    rcases hz with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,ha,hd,had,hr,rfl⟩
    · exact HV z hv
    · exact HMC _ (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,
        hr.trans_le ((le_max_left S T).trans hl0),rfl⟩))
    · exact HMC _ (Or.inr (Or.inr (Or.inr ⟨a,d,ha,hd,had,
        lt_min (hr.trans_le ((le_max_right S T).trans hl0)) (hr.trans_le hm0),rfl⟩)))
  · apply (wideKContext_iff M p A₁ B₁ A₂ B₂ _ _).mpr
    refine ⟨?_,?_,?_,?_⟩
    · intro z hz
      have hpz:z.a<z.d:=by
        rcases lt_or_eq_of_le z.le with h|h
        · exact h
        · exact False.elim ((not_lt_of_ge (z.rate_eq_one h).ge) (ha z hz))
      apply close_from_all M
      exact HMC _ (Or.inr (Or.inl ⟨z.a,z.d,z.k,z.pos,z.den_pos,hpz,
        hAp z (Finset.mem_union_left _ hz),rfl⟩))
    · intro z hz
      exact wide_H_omit M HV p hp u (hl.trans hlu.le) hu hP z (hBp z hz) _ _
    · intro z hz
      have hpz:z.a<z.d:=by
        rcases lt_or_eq_of_le z.le with h|h
        · exact h
        · exact False.elim ((not_lt_of_ge (z.rate_eq_one h).ge) (hc z hz))
      apply close_from_all M
      exact HMC _ (Or.inr (Or.inr (Or.inr ⟨z.a,z.d,z.pos,z.den_pos,hpz,
        lt_min (hAp z (Finset.mem_union_right _ hz)) (hAq z hz),rfl⟩)))
    · intro z hz HB
      exact wide_H_omit M HV q hq v (hm.trans hmv.le) hv hQ z (hBq z hz) _ _
        (wide_B_to_H M HV q hq z z le_rfl _ _ HB)

/-- A full p anchor allows all H positives, including full index one,
    and any compatible proper B positives and B negatives. Pick an
    intermediate proper B scale and an omitted different-prime probe. -/
theorem K_wide_anchor_local (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S T:ℝ) (hT:0<T) (hT1:T<1) (A₁ A₂ B₂:Finset WideProbe)
    (hc:∀ x∈A₂,x.rate<1) (HQ:∀ y∈B₂,T<y.rate)
    (hCD:∀ x∈A₂,∀ y∈B₂,x.rate<y.rate) :
    ∃ M:Model.{0,0},Satisfies M (actualKCut p S T) ∧ ∃ n ss,
      ContextHolds M n ss (wideKContext p A₁ ∅ A₂ B₂) := by
  obtain ⟨m,v,hm0,hm,hmv,hv,hAq,hBq⟩:=choose_wide_band T A₂ B₂ hT.le hT1 hc HQ hCD
  obtain ⟨c,e,hc0,he,hce,hmC,hCv⟩:=exists_rate_between hm hmv hv.le
  obtain ⟨a,d,ha,hd,had,hCa,hAv⟩:=exists_rate_between (rate_pos hc0 he).le hCv hv.le
  have hp:0<p:=(Fact.out : p.Prime).pos
  have hq:0<q:=(Fact.out : q.Prime).pos
  have hN:=upperAug_omit_closed_opposite_divisor p q hpq q hq (dvd_refl q) hc0 he hd
    ((rate_lt_iff he hd).mp hCa) had
  obtain ⟨M,HM,n,ss,_,hnot⟩:=literal_context_countermodel (upperAug p c e) []
    (universalClose (guardedNativeGrant a d q)) hN
  have HV:Satisfies M V0.Axiom:=fun z hz=>HM z (Or.inl (Or.inl hz))
  have HBc:∀ n ss,Holds M n ss (BGrant c e):=
    theorem_sound (upperAug_B p c e hc0) M HM
  have Hdown:∀ x y:Nat,0<y → rate x y≤rate c e → ∀ n ss,Holds M n ss (BGrant x y):=by
    intro x y hy h
    exact B_grant_order M HV x y c e hy ((rate_le_iff hy he).mp h) HBc
  have Hfull:∀ k x y:Nat,∀ n ss,Holds M n ss (guardedNativeGrant x y (p^(k+1))):=by
    intro k x y n ss _
    exact HM _ (Or.inl (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩)))) n ss
  refine ⟨M,?_,n,ss,?_⟩
  · intro z hz
    rcases hz with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,ha,hd,had,hr,rfl⟩
    · exact HV z hv
    · exact Hfull k a d
    · exact Hdown a d hd (hr.le.trans (hm0.trans hmC.le))
  · apply (wideKContext_iff M p A₁ ∅ A₂ B₂ n ss).mpr
    refine ⟨?_,?_,?_,?_⟩
    · intro z hz
      exact close_from_all M _ (Hfull z.k z.a z.d) n ss
    · simp
    · intro z hz
      exact close_from_all M _ (Hdown z.a z.d z.den_pos ((hAq z hz).le.trans hmC.le)) n ss
    · intro z hz HB
      let y:WideProbe:=⟨0,a,d,ha,had.le⟩
      have hy:y.rate≤z.rate:=(hAv.le.trans (hBq z hz))
      have Hq:=wide_B_to_H M HV q hq z y hy n ss HB
      exact hnot (by simpa [y,WideProbe.Hsentence] using Hq)

/-- Complete finite pattern spectrum including endpoint one: a full B
    positive forces all selected probes; a full H positive selects the
    prime anchor and a proper B band; otherwise the two-generator hull
    handles both axes, also at equality to the source cut. -/
theorem actualK_wide_finite_pattern (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t:ℝ} (ht:0<t) (hst:t≤s) (hs:s<1) (A₁ B₁ A₂ B₂:Finset WideProbe)
    (H:KWideCompatible s t A₁ B₁ A₂ B₂) :
    ∃ M:Model.{0,0},Satisfies M (actualKCut p s t) ∧ ∃ n ss,
      ContextHolds M n ss (wideKContext p A₁ B₁ A₂ B₂) := by
  classical
  have hp:0<p:=(Fact.out : p.Prime).pos
  have hs0:0<s:=ht.trans_le hst
  by_cases hBtop:∃ x∈A₂,x.rate=1
  · obtain ⟨x,hx,hx1⟩:=hBtop
    have hb₁:∀ y∈B₁,False:=by
      intro y hy
      have h:=H.2.2 x hx y hy
      rw [hx1] at h
      exact not_lt_of_ge y.rate_le_one h
    have hb₂:∀ y∈B₂,False:=by
      intro y hy
      have h:=H.2.1.2 x hx y hy
      rw [hx1] at h
      exact not_lt_of_ge y.rate_le_one h
    refine ⟨stdCanonical,K_standard_model p hp s t,fun _=>stdCanonical.zero,fun _=>⟨[],Or.inl rfl⟩,?_⟩
    exact (wideKContext_iff _ p A₁ B₁ A₂ B₂ _ _).mpr
      ⟨fun z _=>std_wide_H p hp z _ _,fun z hz=>False.elim (hb₁ z hz),
        fun z _=>std_wide_B z _ _,fun z hz=>False.elim (hb₂ z hz)⟩
  have hc:∀ x∈A₂,x.rate<1:=by
    intro x hx
    exact lt_of_le_of_ne x.rate_le_one (fun h=>hBtop ⟨x,hx,h⟩)
  apply (literal_context_model_compactness _ _).mpr
  intro L hL
  obtain ⟨S,T,hS,hT,hSs,hTt,hL'⟩:=K_finite_source_shrink p hs0 ht L hL
  have hT1:T<1:=hTt.trans (hst.trans_lt hs)
  have HQ:∀ y∈B₂,T<y.rate:=fun y hy=>hTt.trans_le (H.2.1.1 y hy)
  have HCD:=H.2.1.2
  by_cases hHtop:∃ x∈A₁,x.rate=1
  · obtain ⟨x,hx,hx1⟩:=hHtop
    have hb₁:B₁=∅:=Finset.eq_empty_iff_forall_notMem.mpr (by
      intro y hy
      have h:=H.1.2 x hx y hy
      rw [hx1] at h
      exact not_lt_of_ge y.rate_le_one h)
    obtain ⟨M,HM,n,ss,hΓ⟩:=K_wide_anchor_local p q hpq S T hT hT1 A₁ A₂ B₂ hc HQ HCD
    exact ⟨M,fun z hz=>HM z (hL' z hz),n,ss,by simpa [hb₁] using hΓ⟩
  · have ha:∀ x∈A₁,x.rate<1:=by
      intro x hx
      exact lt_of_le_of_ne x.rate_le_one (fun h=>hHtop ⟨x,hx,h⟩)
    have HP:∀ y∈B₁,max S T<y.rate:=by
      intro y hy
      exact (max_lt hSs (hTt.trans_le hst)).trans_le (H.1.1 y hy)
    have HAB:∀ x∈A₁∪A₂,∀ y∈B₁,x.rate<y.rate:=by
      intro x hx y hy
      rcases Finset.mem_union.mp hx with hx|hx
      · exact H.1.2 x hx y hy
      · exact H.2.2 x hx y hy
    obtain ⟨M,HM,n,ss,hΓ⟩:=K_wide_small_local p q hpq hS hT (hSs.trans hs) hT1
      A₁ B₁ A₂ B₂ ha hc HP HQ HAB HCD
    exact ⟨M,fun z hz=>HM z (hL' z hz),n,ss,hΓ⟩

theorem actualK_wide_finite_pattern_iff (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t:ℝ} (ht:0<t) (hst:t≤s) (hs:s<1) (A₁ B₁ A₂ B₂:Finset WideProbe) :
    (∃ M:Model.{0,0},Satisfies M (actualKCut p s t) ∧ ∃ n ss,
      ContextHolds M n ss (wideKContext p A₁ B₁ A₂ B₂)) ↔
      KWideCompatible s t A₁ B₁ A₂ B₂ := by
  constructor
  · rintro ⟨M,HM,n,ss,hΓ⟩
    obtain ⟨hA₁,hB₁,hA₂,hB₂⟩:=(wideKContext_iff M p A₁ B₁ A₂ B₂ n ss).mp hΓ
    have HV:Satisfies M V0.Axiom:=fun z hz=>HM z (Or.inl hz)
    have hp:0<p:=(Fact.out : p.Prime).pos
    have ht1:t<1:=hst.trans_lt hs
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
    · intro y hy
      apply le_of_not_gt
      intro hlt
      have hproper:y.a<y.d:=by
        rcases lt_or_eq_of_le y.le with h|h
        · exact h
        · rw [y.rate_eq_one h] at hlt
          exact False.elim (not_lt_of_ge hs.le hlt)
      exact hB₁ y hy (close_from_all M _
        (HM _ (Or.inr (Or.inl ⟨y.a,y.d,y.k,y.pos,y.den_pos,hproper,hlt,rfl⟩))) n ss)
    · intro x hx y hy
      apply lt_of_not_ge
      intro hle
      exact hB₁ y hy (wide_H_down M HV p hp y x hle n ss (hA₁ x hx))
    · intro y hy
      apply le_of_not_gt
      intro hlt
      have hproper:y.a<y.d:=by
        rcases lt_or_eq_of_le y.le with h|h
        · exact h
        · rw [y.rate_eq_one h] at hlt
          exact False.elim (not_lt_of_ge ht1.le hlt)
      exact hB₂ y hy (close_from_all M _
        (HM _ (Or.inr (Or.inr ⟨y.a,y.d,y.pos,y.den_pos,hproper,hlt,rfl⟩))) n ss)
    · intro x hx y hy
      apply lt_of_not_ge
      intro hle
      exact hB₂ y hy (wide_B_down M HV y x hle n ss (hA₂ x hx))
    · intro x hx y hy
      apply lt_of_not_ge
      intro hle
      exact hB₁ y hy (wide_B_to_H M HV p hp x y hle n ss (hA₂ x hx))
  · exact actualK_wide_finite_pattern p q hpq ht hst hs A₁ B₁ A₂ B₂

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.wideKContext_iff
#print axioms ATGPaperIIIActualMixedCut.K_standard_model
#print axioms ATGPaperIIIActualMixedCut.std_wide_H
#print axioms ATGPaperIIIActualMixedCut.std_wide_B
#print axioms ATGPaperIIIActualMixedCut.K_wide_small_local
#print axioms ATGPaperIIIActualMixedCut.K_wide_anchor_local
#print axioms ATGPaperIIIActualMixedCut.actualK_wide_finite_pattern
#print axioms ATGPaperIIIActualMixedCut.actualK_wide_finite_pattern_iff
