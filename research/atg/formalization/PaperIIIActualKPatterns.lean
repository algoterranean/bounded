import PaperIIIActualKCut
import PaperIIIActualMixedPatternExact
import PaperIIIInterpreterStageOrder
import GuardedCrossSemanticOrder

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
open ATGPaperIIIInterpreterStageOrder ATGPaperIIICNBareNative ATGPaperIIIModNative PaperI.Native
noncomputable section

/-- Probe indices are proper positive rational rates. The power label
    is irrelevant for B; it allows use of the same finite ordering type. -/
def _root_.ATG.GuardedDualPrograms.Probe.Bsentence (z:Probe) : FullFormula := universalClose (BGrant z.a z.d)

/-- In a single V0 model a B grant supplies every fixed positive prime
    power at all smaller or equal rates, through the actual fixed native
    scanner and the internal same-scale power compiler. -/
theorem Bprobe_to_mod (M:Model) (HV:Satisfies M V0.Axiom) (p:Nat) (hp:0<p)
    (x y:Probe) (h:y.rate≤x.rate) (n:NEnv M) (ss:SEnv M)
    (H:Holds M n ss x.Bsentence) : Holds M n ss (y.sentence p) := by
  have HB:∀ n' ss',Holds M n' ss' (BGrant x.a x.d) := by
    intro n' ss'
    exact universalClose_elim M _ n n' ss ss' H
  have hc:y.a*x.d≤x.a*y.d:=(rate_le_iff y.den_pos x.den_pos).mp h
  have HB':∀ n' ss',Holds M n' ss' (BGrant y.a y.d) :=
    B_grant_order M HV y.a y.d x.a x.d y.den_pos hc HB
  have HF:=B_native_fixed_grant M HV y.a y.d y.pos HB'
    (markedCode p) (modCode p) (modCode_valid p hp)
  have HG:∀ n' ss',Holds M n' ss' (pureNativeH p y.a y.d):=
    actual_fixed_to_guarded M HV p y.a y.d hp y.pos HF
  have Hpow:∀ n' ss',Holds M n' ss' (pureNativeH (p^(y.k+1)) y.a y.d):=
    (pureNative_power M HV p y.k y.a y.d hp).mpr HG
  exact close_from_all M _ Hpow n ss

theorem Bprobe_holds_down (M:Model) (HV:Satisfies M V0.Axiom)
    (x y:Probe) (h:x.rate≤y.rate) (n:NEnv M) (ss:SEnv M)
    (H:Holds M n ss y.Bsentence) : Holds M n ss x.Bsentence := by
  have HB:∀ n' ss',Holds M n' ss' (BGrant y.a y.d):=by
    intro n' ss'
    exact universalClose_elim M _ n n' ss ss' H
  have hc:x.a*y.d≤y.a*x.d:=(rate_le_iff x.den_pos y.den_pos).mp h
  exact close_from_all M _ (B_grant_order M HV x.a x.d y.a y.d x.den_pos hc HB) n ss

/-- Finite strict-source shrink: every actual K axiom uses only one
    rational index. A finite list is contained in smaller real cuts.
    Admissibility t≤s need not hold for these preliminary shrunk cuts;
    it is restored during the common hull construction. -/
theorem K_singleton_shrink (p:Nat) {s t:ℝ} (hs:0<s) (ht:0<t)
    (z:FullFormula) (hz:actualKCut p s t z) :
    ∃ S T:ℝ,0<S ∧ 0<T ∧ S<s ∧ T<t ∧ actualKCut p S T z := by
  rcases hz with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,ha,hd,had,h,rfl⟩
  · exact ⟨s/2,t/2,by linarith,by linarith,by linarith,by linarith,Or.inl hv⟩
  · have hh:=rate_pos ha hd
    exact ⟨(rate a d+s)/2,t/2,by linarith,by linarith,by linarith,by linarith,
      Or.inr (Or.inl ⟨a,d,k,ha,hd,had,by linarith,rfl⟩)⟩
  · have hh:=rate_pos ha hd
    exact ⟨s/2,(rate a d+t)/2,by linarith,by linarith,by linarith,by linarith,
      Or.inr (Or.inr ⟨a,d,ha,hd,had,by linarith,rfl⟩)⟩

theorem K_ax_mono (p:Nat) {s t S T:ℝ} (hs:s≤S) (ht:t≤T) :
    ∀ z,actualKCut p s t z→actualKCut p S T z := by
  intro z hz
  rcases hz with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,ha,hd,had,h,rfl⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h.trans_le hs,rfl⟩)
  · exact Or.inr (Or.inr ⟨a,d,ha,hd,had,h.trans_le ht,rfl⟩)

theorem K_finite_source_shrink (p:Nat) {s t:ℝ} (hs:0<s) (ht:0<t) (L:List FullFormula)
    (H:∀ z∈L,actualKCut p s t z) :
    ∃ S T:ℝ,0<S ∧ 0<T ∧ S<s ∧ T<t ∧ ∀ z∈L,actualKCut p S T z := by
  induction L with
  | nil=>exact ⟨s/2,t/2,by linarith,by linarith,by linarith,by linarith,by simp⟩
  | cons z L ih =>
    obtain ⟨S,T,hS,hT,hSs,hTt,hz⟩:=K_singleton_shrink p hs ht z (H z (by simp))
    obtain ⟨S',T',hS',hT',hS's,hT't,hL⟩:=ih (fun w hw=>H w (by simp [hw]))
    refine ⟨max S S',max T T',hS.trans_le (le_max_left ..),hT.trans_le (le_max_left ..),
      max_lt hSs hS's,max_lt hTt hT't,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact K_ax_mono p (le_max_left ..) (le_max_left ..) _ hz
    · exact K_ax_mono p (le_max_right ..) (le_max_right ..) _ (hL _ hw)

/-- Necessary finite sign constraints for the actual K source: forced
    truths in each strict cut, within-axis downward closure, and all
    positive B rates strictly below each negative H rate. -/
def KCompatible (s t:ℝ) (A₁ B₁ A₂ B₂:Finset Probe) : Prop :=
  AxisCutCompatible s A₁ B₁ ∧ AxisCutCompatible t A₂ B₂ ∧
    ∀ x∈A₂,∀ y∈B₁,x.rate<y.rate

/-- Genuine compactness over actual original B source. For finite
    local contexts take a common mixed hull: the p and q bands omit
    negative H and negative B's q scanner respectively; both bands'
    lower cuts dominate the required positive B scale. -/
theorem actualK_finite_pattern (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t:ℝ} (ht:0<t) (hst:t≤s) (hs:s<1)
    (A₁ B₁ A₂ B₂:Finset Probe) (H:KCompatible s t A₁ B₁ A₂ B₂) :
    ∃ M:Model.{0,0},Satisfies M (actualKCut p s t) ∧ ∃ n ss,
      (∀ z∈A₁,Holds M n ss (z.sentence p)) ∧
      (∀ z∈B₁,¬Holds M n ss (z.sentence p)) ∧
      (∀ z∈A₂,Holds M n ss z.Bsentence) ∧
      (∀ z∈B₂,¬Holds M n ss z.Bsentence) := by
  classical
  have hs0:0<s:=ht.trans_le hst
  let Γ:List FullFormula := A₁.toList.map (Probe.sentence p) ++
    B₁.toList.map (fun z=>.not (z.sentence p)) ++
    A₂.toList.map Probe.Bsentence ++ B₂.toList.map (fun z=>.not z.Bsentence)
  have HM:∃ M:Model.{0,0},Satisfies M (actualKCut p s t) ∧ ∃ n ss,ContextHolds M n ss Γ := by
    apply (literal_context_model_compactness _ Γ).mpr
    intro L hL
    obtain ⟨S,T,hS,hT,hSs,hTt,hL'⟩:=K_finite_source_shrink p hs0 ht L hL
    have hmax:max S T<s:=max_lt hSs (hTt.trans_le hst)
    have HP:AxisCompatible (max S T) (A₁∪A₂) B₁ := by
      constructor
      · intro y hy
        exact hmax.trans_le (H.1.1 y hy)
      · intro x hx y hy
        rcases Finset.mem_union.mp hx with hx|hx
        · exact H.1.2 x hx y hy
        · exact H.2.2 x hx y hy
    have HQ:AxisCompatible T A₂ B₂ :=
      ⟨fun y hy=>hTt.trans_le (H.2.1.1 y hy),H.2.1.2⟩
    obtain ⟨l,u,hl0,hl,hlu,hu,hAp,hBp⟩:=choose_axis_band (max S T) (A₁∪A₂) B₁
      (hS.le.trans (le_max_left _ _)) (hmax.trans hs) HP
    obtain ⟨m,v,hm0,hm,hmv,hv,hAq,hBq⟩:=choose_axis_band T A₂ B₂ hT.le
      (hTt.trans (hst.trans_lt hs)) HQ
    obtain ⟨M,HC,⟨w⟩,hP,hQ⟩:=twoPrime_joint_upper_band p q hpq hl hm
      (min_le_left l m) (min_le_right l m) hlu hmv hu hv
    have HMC:Satisfies M (mixedCut p q l m (min l m)):=
      (mixedCut_models_closed M p q l m (min l m)).mpr HC
    have HV:Satisfies M V0.Axiom:=fun z hz=>HMC z (Or.inl hz)
    refine ⟨M,?_,fun _=>M.zero,fun _=>w,?_⟩
    · intro z hz
      rcases hL' z hz with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,ha,hd,had,hr,rfl⟩
      · exact HV z hv
      · exact HMC _ (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,
          hr.trans_le ((le_max_left S T).trans hl0),rfl⟩))
      · exact HMC _ (Or.inr (Or.inr (Or.inr ⟨a,d,ha,hd,had,
          lt_min (hr.trans_le ((le_max_right S T).trans hl0)) (hr.trans_le hm0),rfl⟩)))
    · intro f hf
      simp only [Γ,List.mem_append,List.mem_map,Finset.mem_toList] at hf
      rcases hf with (((⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)|⟨z,hz,rfl⟩)|⟨z,hz,rfl⟩)
      · apply close_from_all M
        exact HMC _ (Or.inr (Or.inl ⟨z.a,z.d,z.k,z.pos,z.den_pos,z.proper,
          hAp z (Finset.mem_union_left _ hz),rfl⟩))
      · exact hP z.k z.a z.d z.pos z.den_pos z.proper (hBp z hz) _ _
      · apply close_from_all M
        exact HMC _ (Or.inr (Or.inr (Or.inr ⟨z.a,z.d,z.pos,z.den_pos,z.proper,
          lt_min (hAp z (Finset.mem_union_right _ hz)) (hAq z hz),rfl⟩)))
      · intro HB
        exact hQ z.k z.a z.d z.pos z.den_pos z.proper (hBq z hz) _ _
          (Bprobe_to_mod M HV q (Fact.out : q.Prime).pos z z le_rfl _ _ HB)
  obtain ⟨M,H,n,ss,hΓ⟩:=HM
  refine ⟨M,H,n,ss,?_,?_,?_,?_⟩
  · intro z hz
    exact hΓ _ (by
      simp only [Γ,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inl (Or.inl (Or.inl ⟨z,hz,rfl⟩)))
  · intro z hz
    exact hΓ (.not (z.sentence p)) (by
      simp only [Γ,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inl (Or.inl (Or.inr ⟨z,hz,rfl⟩)))
  · intro z hz
    exact hΓ _ (by
      simp only [Γ,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inl (Or.inr ⟨z,hz,rfl⟩))
  · intro z hz
    exact hΓ (.not z.Bsentence) (by
      simp only [Γ,List.mem_append,List.mem_map,Finset.mem_toList]
      exact Or.inr ⟨z,hz,rfl⟩)

/-- Exact necessity and sufficiency for proper positive K atoms. The
    general B-positive → modular p-positive implication is accounted for.
    This does not yet include the rational index-one endpoint. -/
theorem actualK_finite_pattern_iff (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t:ℝ} (ht:0<t) (hst:t≤s) (hs:s<1) (A₁ B₁ A₂ B₂:Finset Probe) :
    (∃ M:Model.{0,0},Satisfies M (actualKCut p s t) ∧ ∃ n ss,
      (∀ z∈A₁,Holds M n ss (z.sentence p)) ∧
      (∀ z∈B₁,¬Holds M n ss (z.sentence p)) ∧
      (∀ z∈A₂,Holds M n ss z.Bsentence) ∧
      (∀ z∈B₂,¬Holds M n ss z.Bsentence)) ↔ KCompatible s t A₁ B₁ A₂ B₂ := by
  constructor
  · rintro ⟨M,HM,n,ss,hA₁,hB₁,hA₂,hB₂⟩
    have HV:Satisfies M V0.Axiom:=fun z hz=>HM z (Or.inl hz)
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
    · intro y hy
      apply le_of_not_gt
      intro hlt
      exact hB₁ y hy (close_from_all M _
        (HM _ (Or.inr (Or.inl ⟨y.a,y.d,y.k,y.pos,y.den_pos,y.proper,hlt,rfl⟩))) n ss)
    · intro x hx y hy
      apply lt_of_not_ge
      intro hle
      exact hB₁ y hy (probe_holds_down M HV p (Fact.out : p.Prime).pos y x hle n ss (hA₁ x hx))
    · intro y hy
      apply le_of_not_gt
      intro hlt
      exact hB₂ y hy (close_from_all M _
        (HM _ (Or.inr (Or.inr ⟨y.a,y.d,y.pos,y.den_pos,y.proper,hlt,rfl⟩))) n ss)
    · intro x hx y hy
      apply lt_of_not_ge
      intro hle
      exact hB₂ y hy (Bprobe_holds_down M HV y x hle n ss (hA₂ x hx))
    · intro x hx y hy
      apply lt_of_not_ge
      intro hle
      exact hB₁ y hy (Bprobe_to_mod M HV p (Fact.out : p.Prime).pos x y hle n ss (hA₂ x hx))
  · exact actualK_finite_pattern p q hpq ht hst hs A₁ B₁ A₂ B₂

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.Bprobe_to_mod
#print axioms ATGPaperIIIActualMixedCut.Bprobe_holds_down
#print axioms ATGPaperIIIActualMixedCut.K_singleton_shrink
#print axioms ATGPaperIIIActualMixedCut.K_ax_mono
#print axioms ATGPaperIIIActualMixedCut.K_finite_source_shrink
#print axioms ATGPaperIIIActualMixedCut.actualK_finite_pattern
#print axioms ATGPaperIIIActualMixedCut.actualK_finite_pattern_iff
