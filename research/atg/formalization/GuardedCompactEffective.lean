import GuardedCompactBoxEnumeration

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedDualPrograms ATG.PaperIIICatalan
open ATGPaperIIICNBareNative Set
noncomputable section

def axisVal (i : Bool) (u : ResourcePoint) : ℝ := if i then u.2 else u.1
def axisRep (L : List SideProbe) (i : Bool) (r : Nat×Nat) : Prop :=
  0<r.1 ∧ r.1≤r.2 ∧
    ((r.1=r.2 ∧ ∀ z∈L,z.1≠i) ∨
     ∃ z∈L,z.1=i ∧ r=(z.2.a,z.2.d) ∧ ∀ w∈L,w.1=i→z.2.rate≤w.2.rate)

theorem axisRep_exists (L : List SideProbe) (i : Bool) : ∃ r,axisRep L i r := by
  classical
  let S := L.toFinset.filter (fun z=>z.1=i)
  by_cases h : S.Nonempty
  · obtain ⟨z,hz,hmin⟩:=S.exists_min_image (fun z=>z.2.rate) h
    have hz' := Finset.mem_filter.mp hz
    refine ⟨(z.2.a,z.2.d),z.2.pos,z.2.proper.le,Or.inr ⟨z,List.mem_toFinset.mp hz'.1,hz'.2,rfl,?_⟩⟩
    intro w hw hi
    exact hmin w (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw,hi⟩)
  · refine ⟨(1,1),by decide,le_rfl,Or.inl ⟨rfl,?_⟩⟩
    intro w hw hi
    exact h ⟨w,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw,hi⟩⟩

theorem axisRep_region (L : List SideProbe) (i : Bool) (r : Nat×Nat) (hr : axisRep L i r)
    (u : ResourcePoint) (hu : properPoint u) :
    rate r.1 r.2<axisVal i u ↔ ∃ z∈L,z.1=i ∧ u∈probeRegion z := by
  rcases hr.2.2 with ⟨he,hnone⟩|⟨z,hz,hzi,hr,hmin⟩
  · have hh : rate r.1 r.2=1 := by rw [←he]; exact rate_self_one hr.1
    have hv : axisVal i u≤1 := by
      cases i
      · exact hu.2.2.1
      · exact hu.2.2.2
    constructor
    · intro h
      rw [hh] at h
      exact (not_lt_of_ge hv h).elim
    · rintro ⟨z,hz,hzi,_⟩
      exact (hnone z hz hzi).elim
  · rw [hr]
    constructor
    · intro h
      exact ⟨z,hz,hzi,by simpa [probeRegion,sideAdmitted,hzi,axisVal,Probe.rate] using h⟩
    · rintro ⟨w,hw,hwi,had⟩
      have hw' : w.2.rate<axisVal i u := by simpa [probeRegion,sideAdmitted,hwi,axisVal] using had
      exact (hmin w hw hwi).trans_lt hw'

theorem closedPrime_power_holds (M : Model) (hV : Satisfies M V0.Axiom)
    (p k a d : Nat) (hp : 0<p) (n : NEnv M) (ss : SEnv M)
    (h : Holds M n ss (firstBoxGrant p a d)) :
    Holds M n ss (universalClose (guardedNativeGrant a d (p^(k+1)))) := by
  have hprime : ∀ n' s',Holds M n' s' (guardedNativeGrant a d p) :=
    fun n' s'=>universalClose_elim M _ n n' ss s' h
  have hpow := (pureNative_power M hV p k a d hp).mpr hprime
  let T : Theory := fun x=>x=guardedNativeGrant a d (p^(k+1))
  have hT : Satisfies M T := by
    rintro w rfl
    exact hpow
  exact closedSeed_satisfies M T hT _ ⟨_,rfl,rfl⟩ n ss

theorem axisRep_holds (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (L : List SideProbe) (i : Bool) (r : Nat×Nat) (hr : axisRep L i r)
    (M : Model) (hV : Satisfies M V0.Axiom) (n : NEnv M) (ss : SEnv M)
    (hh : r.1<r.2) (h : Holds M n ss (firstBoxGrant (if i then q else p) r.1 r.2)) :
    ∃ z∈L,Holds M n ss (sideGrant p q z) := by
  rcases hr.2.2 with ⟨he,_⟩|⟨z,hz,hzi,hr,_⟩
  · exact ((not_lt_of_ge he.ge) hh).elim
  · refine ⟨z,hz,?_⟩
    rw [hr] at h
    have hp : 0<(if i then q else p) := by
      cases i
      · exact (Fact.out : p.Prime).pos
      · exact (Fact.out : q.Prime).pos
    have hw:=closedPrime_power_holds M hV (if i then q else p) z.2.k z.2.a z.2.d hp n ss h
    simpa [sideGrant,Probe.sentence,hzi] using hw

theorem boxFormula_holds (p q : Nat) (r : BoxCode) (M : Model) (n : NEnv M) (ss : SEnv M) :
    Holds M n ss (boxFormula p q r) ↔
      (r.1.1<r.1.2 ∧ Holds M n ss (firstBoxGrant p r.1.1 r.1.2)) ∨
      (r.2.1<r.2.2 ∧ Holds M n ss (firstBoxGrant q r.2.1 r.2.2)) := by
  by_cases h1:r.1.1<r.1.2 <;> by_cases h2:r.2.1<r.2.2 <;> simp [boxFormula,disjunction,Holds,h1,h2]

/-- Every common clause of arbitrary fixed prime powers is semantically
    entailed by a single common canonical two-axis prime-only box clause,
    via actual least-rate probes and bare V0 prime-power projection. -/
theorem commonBox_entails_clause (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (A : Set ResourcePoint) (hA : ∀ u∈A,properPoint u) (L : List SideProbe)
    (hL : ∀ u∈A,∃ a∈L,u∈probeRegion a)
    (M : Model) (hM : Satisfies M (commonBoxSeed p q A)) (n : NEnv M) (ss : SEnv M) :
    Holds M n ss (disjunction (L.map (sideGrant p q))) := by
  obtain ⟨r,hr⟩:=axisRep_exists L false
  obtain ⟨s,hs⟩:=axisRep_exists L true
  have hv : validBox (r,s) := ⟨hr.1,hr.2.1,hs.1,hs.2.1⟩
  have havoid : boxAvoid A (r,s) := by
    intro u hu
    obtain ⟨z,hz,hp⟩:=hL u hu
    cases hi:z.1
    · exact Or.inl ((axisRep_region L false r hr u (hA u hu)).mpr ⟨z,hz,hi,hp⟩)
    · exact Or.inr ((axisRep_region L true s hs u (hA u hu)).mpr ⟨z,hz,hi,hp⟩)
  have hV : Satisfies M V0.Axiom := (closedSeed_models_iff M V0.Axiom).mp (fun w hw=>hM w (Or.inl hw))
  have hbox := hM _ (Or.inr ⟨(r,s),hv,havoid,rfl⟩) n ss
  have hh := (boxFormula_holds p q (r,s) M n ss).mp hbox
  have hz : ∃ z∈L,Holds M n ss (sideGrant p q z) := by
    rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact axisRep_holds p q L false r hr M hV n ss h1 h2
    · exact axisRep_holds p q L true s hs M hV n ss h1 h2
  obtain ⟨z,hz,h⟩:=hz
  exact (disjunction_holds M n ss _).mpr ⟨sideGrant p q z,List.mem_map_of_mem hz,h⟩

theorem compactBox_models_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A : Set ResourcePoint) (hA : IsCompact A) (hn : A.Nonempty)
    (hP : ∀ u∈A,properPoint u) (M : Model) :
    Satisfies M (commonBoxSeed p q A) ↔ Satisfies M (commonClauseSeed p q A) := by
  constructor
  · intro h z hz n ss
    rcases hz with hv|⟨L,hL,rfl⟩
    · exact h z (Or.inl hv) n ss
    · exact commonBox_entails_clause p q A hP L hL M h n ss
  · intro h z hz n ss
    have hc := commonBoxSeed_sound p q hpq A hP z hz
    have hp := (compact_common_clause_presentation p q hpq A hA hn hP z).mp hc
    exact sound hp.2 M h n ss (by simp [ContextHolds])

theorem rationalRect_proper (R : RationalRect) (u : ResourcePoint) (hu : u∈R.region) :
    properPoint u ∧ u.1<1 ∧ u.2<1 := by
  obtain ⟨hlx,hly⟩:=validBox_den R.lo R.loValid
  obtain ⟨hhx,hhy⟩:=validBox_den R.hi (properBox_valid _ R.hiValid)
  have hposx : 0<boxX R.lo := rate_pos R.loValid.1 hlx
  have hposy : 0<boxY R.lo := rate_pos R.loValid.2.2.1 hly
  have h1x : boxX R.hi<1 := rate_proper hhx R.hiValid.2.1
  have h1y : boxY R.hi<1 := rate_proper hhy R.hiValid.2.2.2
  have hx := hu.2.1.trans_lt h1x
  have hy := hu.2.2.2.trans_lt h1y
  exact ⟨⟨hposx.trans_le hu.1,hposy.trans_le hu.2.2.1,hx.le,hy.le⟩,hx,hy⟩

/-- Exact compact c.e. axiomatizability criterion with canonical rational
    lower-box negative information. Only the STANDARD general first-order
    completeness and effective theorem enumeration principles are stated as
    explicit premises; geometric separation, code search, clipping,
    concrete c.e. box seed, and model equivalence are all checked. -/
theorem compact_effective_lower_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (R : RationalRect) (A : Set ResourcePoint) (hA : IsCompact A) (hAn : A.Nonempty)
    (hU : relativeUpper R.region A)
    (hComplete : ∀ T : Theory,semanticClosed T=syntacticClosed T)
    (hEnum : ∀ T : Theory,GodelEnumerable T→GodelEnumerable (syntacticClosed T)) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q A) ↔
      CEOpenLowerCover R.region A := by
  have hP : ∀ u∈A,properPoint u := fun u hu=>(rationalRect_proper R u (hU.1 hu)).1
  constructor
  · rintro ⟨T,hT,hEq⟩
    have he:=hEnum T hT
    rw [hEq] at he
    exact common_enumeration_open_cover p q hpq _ A hA hAn hU (rationalRect_proper R) he
  · intro h
    have he := commonBoxSeed_godelEnumerable p q A (cover_open_recovers_boxes R A hU h)
    refine ⟨commonBoxSeed p q A,he,?_⟩
    have hs : semanticClosed (commonBoxSeed p q A)=semanticClosed (commonClauseSeed p q A) := by
      funext z
      apply propext
      constructor <;> rintro ⟨hsc,h⟩
      · exact ⟨hsc,fun M hm=>h M ((compactBox_models_iff p q hpq A hA hAn hP M).mpr hm)⟩
      · exact ⟨hsc,fun M hm=>h M ((compactBox_models_iff p q hpq A hA hAn hP M).mp hm)⟩
    rw [←hComplete,hs,hComplete]
    funext z
    exact propext (compact_common_clause_presentation p q hpq A hA hAn hP z).symm

#print axioms axisRep_exists
#print axioms axisRep_region
#print axioms closedPrime_power_holds
#print axioms axisRep_holds
#print axioms boxFormula_holds
#print axioms commonBox_entails_clause
#print axioms compactBox_models_iff
#print axioms rationalRect_proper
#print axioms compact_effective_lower_iff
end
end ATG.GuardedResourcePrograms
