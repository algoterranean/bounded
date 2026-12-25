import GuardedCompactEffective
import GuardedPowerAxiomEnumeration

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedDualPrograms ATG.PaperIIICatalan
noncomputable section

abbrev PowerBoxCode := BoxCode×(Nat×Nat)

/-- Same geometric lower box but with a separately specified actual prime
power on each active axis. No arithmetic projection between moduli. -/
def powerAxisList (p : Nat) (r : Nat×Nat) (k : Nat) : List FullFormula :=
  if r.1<r.2 then [universalClose (guardedNativeGrant r.1 r.2 (p^(k+1)))] else []

def powerBoxList (p q : Nat) (r : PowerBoxCode) : List FullFormula :=
  powerAxisList p r.1.1 r.2.1 ++ powerAxisList q r.1.2 r.2.2

def powerBoxFormula (p q : Nat) (r : PowerBoxCode) : FullFormula :=
  disjunction (powerBoxList p q r)

def commonPowerBoxSeed (p q : Nat) (A : Set ResourcePoint) : Theory :=
  fun z=>closedSeed V0.Axiom z ∨ ∃ r : PowerBoxCode,
    validBox r.1 ∧ boxAvoid A r.1 ∧ z=powerBoxFormula p q r

/-- A uniform list independent of the choice of source point is required
for common clauses. Construct it directly from the active box coordinates. -/
def powerBoxProbes (r : PowerBoxCode) (hr : validBox r.1) : List SideProbe :=
  (if h : r.1.1.1<r.1.1.2 then [(false,⟨r.2.1,r.1.1.1,r.1.1.2,hr.1,h⟩)] else [])++
  (if h : r.1.2.1<r.1.2.2 then [(true,⟨r.2.2,r.1.2.1,r.1.2.2,hr.2.2.1,h⟩)] else [])

theorem powerBoxProbes_list (p q : Nat) (r : PowerBoxCode) (hr : validBox r.1) :
    (powerBoxProbes r hr).map (sideGrant p q)=powerBoxList p q r := by
  by_cases h1:r.1.1.1<r.1.1.2 <;> by_cases h2:r.1.2.1<r.1.2.2 <;>
    simp [powerBoxProbes,powerBoxList,powerAxisList,h1,h2,sideGrant,Probe.sentence]

theorem powerBoxProbes_region (r : PowerBoxCode) (hr : validBox r.1)
    (u : ResourcePoint) (hu : properPoint u) :
    (boxX r.1<u.1 ∨ boxY r.1<u.2) ↔ ∃ z∈powerBoxProbes r hr,u∈probeRegion z := by
  rcases r with ⟨⟨⟨a,d⟩,⟨b,e⟩⟩,⟨k,l⟩⟩
  simp only [validBox,Prod.fst,Prod.snd] at hr
  obtain ⟨ha,had,hb,hbe⟩:=hr
  by_cases h1:a<d
  · by_cases h2:b<e
    · simp [powerBoxProbes,h1,h2,boxX,boxY,probeRegion,sideAdmitted,Probe.rate]
    · have he : b=e := by omega
      simp [powerBoxProbes,h1,h2,boxX,boxY,probeRegion,sideAdmitted,Probe.rate,←he,
        rate_self_one hb,not_lt_of_ge hu.2.2.2]
  · have hd : a=d := by omega
    by_cases h2:b<e
    · simp [powerBoxProbes,h1,h2,boxX,boxY,probeRegion,sideAdmitted,Probe.rate,←hd,
        rate_self_one ha,not_lt_of_ge hu.2.2.1]
    · have he : b=e := by omega
      simp [powerBoxProbes,h1,h2,boxX,boxY,probeRegion,sideAdmitted,Probe.rate,←hd,←he,
        rate_self_one ha,rate_self_one hb,not_lt_of_ge hu.2.2.1,not_lt_of_ge hu.2.2.2]

theorem powerBoxSeed_subset_common (p q : Nat) (A : Set ResourcePoint)
    (hA : ∀ u∈A,properPoint u) (z : FullFormula) (hz : commonPowerBoxSeed p q A z) :
    commonClauseSeed p q A z := by
  rcases hz with hv|⟨r,hr,ha,rfl⟩
  · exact Or.inl hv
  · exact Or.inr ⟨powerBoxProbes r hr,
      fun u hu=>(powerBoxProbes_region r hr u (hA u hu)).mp (ha u hu),
      by rw [powerBoxProbes_list];rfl⟩

/-- Retain the original exponent on a least-rate probe. If the axis is
absent, its threshold equals one and no literal occurs. -/
theorem axisRep_power (p q : Nat) (L : List SideProbe) (i : Bool) (r : Nat×Nat)
    (hr : axisRep L i r) :
    ∃ k,∀ v∈powerAxisList (if i then q else p) r k,v∈L.map (sideGrant p q) := by
  rcases hr.2.2 with ⟨he,hnone⟩|⟨z,hz,hzi,hr,hmin⟩
  · exact ⟨0,by simp [powerAxisList,he]⟩
  · refine ⟨z.2.k,?_⟩
    intro v hv
    rw [hr,powerAxisList,if_pos z.2.proper,List.mem_singleton] at hv
    rw [hv]
    have he : sideGrant p q z=universalClose (guardedNativeGrant z.2.a z.2.d
        ((if i then q else p)^(z.2.k+1))) := by simp [sideGrant,Probe.sentence,hzi]
    rw [←he]
    exact List.mem_map_of_mem hz

theorem disjunction_from_subset {T : Theory} {Γ : List FullFormula}
    (L R : List FullFormula) (h : Derives T Γ (disjunction L))
    (hs : ∀ v∈L,v∈R) : Derives T Γ (disjunction R) := by
  apply disjunction_imp_result L _ h
  intro v hv
  exact .impI (disjunction_insert R (hs v hv) (.hyp (by simp)))

theorem commonClause_from_powerBox (p q : Nat) (A : Set ResourcePoint)
    (hA : ∀ u∈A,properPoint u) (L : List SideProbe)
    (hL : ∀ u∈A,∃ a∈L,u∈probeRegion a) :
    Provable (commonPowerBoxSeed p q A) (disjunction (L.map (sideGrant p q))) := by
  obtain ⟨r,hr⟩:=axisRep_exists L false
  obtain ⟨s,hs⟩:=axisRep_exists L true
  obtain ⟨k,hk⟩:=axisRep_power p q L false r hr
  obtain ⟨l,hl⟩:=axisRep_power p q L true s hs
  let B : PowerBoxCode := ((r,s),(k,l))
  have hv : validBox B.1 := ⟨hr.1,hr.2.1,hs.1,hs.2.1⟩
  have havoid : boxAvoid A B.1 := by
    intro u hu
    obtain ⟨z,hz,hp⟩:=hL u hu
    cases hi:z.1
    · exact Or.inl ((axisRep_region L false r hr u (hA u hu)).mpr ⟨z,hz,hi,hp⟩)
    · exact Or.inr ((axisRep_region L true s hs u (hA u hu)).mpr ⟨z,hz,hi,hp⟩)
  have hbox : Provable (commonPowerBoxSeed p q A) (powerBoxFormula p q B) :=
    .axiomOf (Or.inr ⟨B,hv,havoid,rfl⟩)
  apply disjunction_from_subset (powerBoxList p q B) _ hbox
  intro v hv
  rcases List.mem_append.mp hv with hh|hh
  · exact hk v hh
  · exact hl v hh

/-- No semantic completeness premise. Each common clause has a literal
subset box clause with the SAME original exponent on each chosen probe,
and the natural deduction disjunction rule suffices. -/
theorem compact_common_powerBox_presentation (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A : Set ResourcePoint) (hA : IsCompact A) (hn : A.Nonempty)
    (hP : ∀ u∈A,properPoint u) :
    syntacticClosed (commonPowerBoxSeed p q A)=compactCommon p q A := by
  funext z
  apply propext
  rw [compact_common_clause_presentation p q hpq A hA hn hP z]
  constructor
  · rintro ⟨hs,hd⟩
    exact ⟨hs,derives_mono (powerBoxSeed_subset_common p q A hP) hd⟩
  · rintro ⟨hs,hd⟩
    refine ⟨hs,derives_replace ?_ hd⟩
    rintro w (hv|⟨L,hL,rfl⟩)
    · exact .axiomOf (Or.inl hv)
    · exact commonClause_from_powerBox p q A hP L hL

#print axioms powerBoxProbes_region
#print axioms powerBoxSeed_subset_common
#print axioms axisRep_power
#print axioms commonClause_from_powerBox
#print axioms compact_common_powerBox_presentation
end
end ATG.GuardedResourcePrograms
