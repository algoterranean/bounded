import GuardedActualCatalan
import Mathlib.Topology.Compactness.Compact

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIII ATG.GuardedDualPrograms ATG.PaperIIICatalan
open Set
noncomputable section

abbrev ResourcePoint := ℝ×ℝ

def properPoint (u : ResourcePoint) : Prop := 0<u.1 ∧ 0<u.2 ∧ u.1≤1 ∧ u.2≤1
def dominates (u v : ResourcePoint) : Prop := u.1≤v.1 ∧ u.2≤v.2
def mixedPointTheory (p q : Nat) (u : ResourcePoint) : Theory :=
  closedTwoPrimeConsequences p q u.1 u.2 0

def compactCommon (p q : Nat) (A : Set ResourcePoint) : Theory :=
  fun z=>∀ u∈A,mixedPointTheory p q u z
def upward (A : Set ResourcePoint) : Set ResourcePoint :=
  {v | ∃ u∈A,dominates u v}

def probeRegion (z : SideProbe) : Set ResourcePoint :=
  {u | sideAdmitted u.1 u.2 z}

theorem probeRegion_open (z : SideProbe) : IsOpen (probeRegion z) := by
  rcases z with ⟨i,z⟩
  cases i
  · exact isOpen_lt continuous_const continuous_fst
  · exact isOpen_lt continuous_const continuous_snd

theorem arbitrary_point_separates (u v : ResourcePoint) (hu : properPoint u) (hv : properPoint v)
    (h : ¬dominates u v) :
    ∃ z : SideProbe, u∈probeRegion z ∧ v∉probeRegion z := by
  by_cases h1 : u.1≤v.1
  · have h2 : v.2<u.2 := lt_of_not_ge (fun hh=>h ⟨h1,hh⟩)
    obtain ⟨a,d,ha,hd,had,hlo,hhi⟩:=exists_rate_between hv.2.1.le h2 hu.2.2.2
    exact ⟨(true,⟨0,a,d,ha,had⟩),hhi,not_lt_of_ge hlo.le⟩
  · have h2 : v.1<u.1 := lt_of_not_ge h1
    obtain ⟨a,d,ha,hd,had,hlo,hhi⟩:=exists_rate_between hv.1.le h2 hu.2.2.1
    exact ⟨(false,⟨0,a,d,ha,had⟩),hhi,not_lt_of_ge hlo.le⟩

theorem mixedPoint_mono (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {u v : ResourcePoint} (hu : properPoint u) (hv : properPoint v) (h : dominates u v) :
    Incl (mixedPointTheory p q u) (mixedPointTheory p q v) := by
  exact (closedTwoPrime_order p q hpq hu.1 hu.2.1 hv.1 hv.2.1 hu.2.2.1 hu.2.2.2 hv.2.2.1 hv.2.2.2
    hu.1.le hu.2.1.le hv.1.le hv.2.1.le).mpr h

theorem mixedPoint_clause (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (u : ResourcePoint) (hu : properPoint u) (L : List SideProbe) :
    mixedPointTheory p q u (disjunction (L.map (sideGrant p q))) ↔ ∃ z∈L,u∈probeRegion z := by
  have hs : fullScoped 0 0 (disjunction (L.map (sideGrant p q))) := by
    apply (closed_iff_shiftStable _).mpr
    apply disjunction_stable
    intro z hz
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
    exact (closed_iff_shiftStable _).mp (sideGrant_closed p q w)
  unfold mixedPointTheory closedTwoPrimeConsequences
  rw [mixed_clause_exact p q hpq hu.1 hu.2.1 hu.2.2.1 hu.2.2.2]
  exact and_iff_right hs

/-- The finite clause separating a compact family from a point is
    actually constructed from an open subcover of literal probe regions. -/
theorem compact_separating_clause (A : Set ResourcePoint) (hA : IsCompact A)
    (hproper : ∀ u∈A,properPoint u) (v : ResourcePoint) (hv : properPoint v)
    (h : ¬∃ u∈A,dominates u v) :
    ∃ L : List SideProbe, (∀ u∈A,∃ z∈L,u∈probeRegion z) ∧
      (∀ z∈L,v∉probeRegion z) := by
  classical
  let Bad := {z : SideProbe // v∉probeRegion z}
  let U : Bad→Set ResourcePoint := fun z=>probeRegion z.val
  have hcover : A⊆⋃ z,U z := by
    intro u hu
    have hnot : ¬dominates u v := fun huv=>h ⟨u,hu,huv⟩
    obtain ⟨z,hz,hvnot⟩:=arbitrary_point_separates u v (hproper u hu) hv hnot
    exact mem_iUnion.mpr ⟨⟨z,hvnot⟩,hz⟩
  obtain ⟨K,hK⟩:=hA.elim_finite_subcover U (fun z=>probeRegion_open z.val) hcover
  refine ⟨K.toList.map Subtype.val,?_,?_⟩
  · intro u hu
    obtain ⟨z,hz,hu'⟩:=mem_iUnion₂.mp (hK hu)
    exact ⟨z.val,List.mem_map.mpr ⟨z,Finset.mem_toList.mpr hz,rfl⟩,hu'⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hz
    exact w.property

/-- Genuine compact-family theorem order: containment of actual common
    literal theorem sets is equivalent to upward-saturation domination.
    Compactness is parameter-space Euclidean compactness, not model
    compactness or an abstract order axiom. -/
theorem actual_compact_order (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A B : Set ResourcePoint) (hA : IsCompact A)
    (hAP : ∀ u∈A,properPoint u) (hBP : ∀ u∈B,properPoint u) :
    Incl (compactCommon p q A) (compactCommon p q B) ↔ ∀ v∈B,∃ u∈A,dominates u v := by
  constructor
  · intro hc v hv
    by_contra h
    obtain ⟨L,h1,h2⟩:=compact_separating_clause A hA hAP v (hBP v hv) h
    let z:=disjunction (L.map (sideGrant p q))
    have hA' : compactCommon p q A z := fun u hu=>(mixedPoint_clause p q hpq u (hAP u hu) L).mpr (h1 u hu)
    have hB' := hc hA' v hv
    obtain ⟨w,hw,hw'⟩:=(mixedPoint_clause p q hpq v (hBP v hv) L).mp hB'
    exact h2 w hw hw'
  · intro H z hz v hv
    obtain ⟨u,hu,huv⟩:=H v hv
    exact mixedPoint_mono p q hpq (hAP u hu) (hBP v hv) huv (hz u hu)

theorem upward_order_iff (A B : Set ResourcePoint) :
    (∀ v∈B,∃ u∈A,dominates u v) ↔ upward B⊆upward A := by
  constructor
  · intro H w hw
    obtain ⟨v,hv,hvw⟩:=hw
    obtain ⟨u,hu,huv⟩:=H v hv
    exact ⟨u,hu,⟨huv.1.trans hvw.1,huv.2.trans hvw.2⟩⟩
  · intro H v hv
    exact H ⟨v,hv,⟨le_rfl,le_rfl⟩⟩

theorem actual_compact_upward_order (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A B : Set ResourcePoint) (hA : IsCompact A)
    (hAP : ∀ u∈A,properPoint u) (hBP : ∀ u∈B,properPoint u) :
    Incl (compactCommon p q A) (compactCommon p q B) ↔ upward B⊆upward A :=
  (actual_compact_order p q hpq A B hA hAP hBP).trans (upward_order_iff A B)

#print axioms probeRegion_open
#print axioms arbitrary_point_separates
#print axioms mixedPoint_mono
#print axioms mixedPoint_clause
#print axioms compact_separating_clause
#print axioms actual_compact_order
#print axioms upward_order_iff
#print axioms actual_compact_upward_order
end
end ATG.GuardedResourcePrograms
