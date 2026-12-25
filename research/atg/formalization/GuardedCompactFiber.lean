import GuardedCompactPresentation
import GuardedEffectivityCardinality

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIII
open Set
open scoped Cardinal
noncomputable section

def FiberParameter := Set.Ioo (1/4:ℝ) (3/10:ℝ)
def frontierPoint (x : ℝ) : ResourcePoint := (1-x,x)
def fixedFiber (x : FiberParameter) : Set ResourcePoint :=
  {frontierPoint (1/4),frontierPoint (3/10),frontierPoint x.val}

theorem fixedFiber_compact (x : FiberParameter) : IsCompact (fixedFiber x) := by
  exact Set.Finite.isCompact (by unfold fixedFiber; exact Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))

theorem fixedFiber_proper (x : FiberParameter) : ∀ u∈fixedFiber x,properPoint u := by
  intro u hu
  have hx : (1/4:ℝ)<x.val ∧ x.val<3/10 := x.property
  simp only [fixedFiber,Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl|rfl <;> unfold properPoint frontierPoint <;> dsimp <;>
    exact ⟨by linarith [hx.1,hx.2],by linarith [hx.1,hx.2],by linarith [hx.1,hx.2],by linarith [hx.1,hx.2]⟩

theorem frontierPoint_dominates_eq {x y : ℝ} (h : dominates (frontierPoint x) (frontierPoint y)) : x=y := by
  unfold dominates frontierPoint at h
  dsimp at h
  linarith [h.1,h.2]

/-- A continuum of compact families containing both fixed endpoints:
    every branch contains the same attained individual resource minima. -/
def fiberTheory (p q : Nat) (x : FiberParameter) : Theory := compactCommon p q (fixedFiber x)

theorem fiberTheory_order (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (x y : FiberParameter) : Incl (fiberTheory p q x) (fiberTheory p q y) ↔ x=y := by
  constructor
  · intro H
    obtain ⟨u,hu,hd⟩:=((actual_compact_order p q hpq (fixedFiber x) (fixedFiber y)
      (fixedFiber_compact x) (fixedFiber_proper x) (fixedFiber_proper y)).mp H)
      (frontierPoint y.val) (by simp [fixedFiber])
    have hy := y.property
    simp only [fixedFiber,Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl
    · have h:=frontierPoint_dominates_eq hd
      exact False.elim (by linarith [hy.1])
    · have h:=frontierPoint_dominates_eq hd
      exact False.elim (by linarith [hy.2])
    · exact Subtype.ext (frontierPoint_dominates_eq hd)
  · rintro rfl z hz
    exact hz

theorem fiberTheory_injective (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Function.Injective (fiberTheory p q) := by
  intro x y h
  apply (fiberTheory_order p q hpq x y).mp
  rw [h]
  exact fun _ h=>h

theorem fiber_first_exact (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (x : FiberParameter) (k a d : Nat) (ha : 0<a) (hd : 0<d) (had : a<d) :
    fiberTheory p q x (universalClose (guardedNativeGrant a d (p^(k+1)))) ↔ rate a d<7/10 := by
  constructor
  · intro H
    let u := frontierPoint (3/10)
    have hu : u∈fixedFiber x := by simp [u,fixedFiber]
    have hp := fixedFiber_proper x u hu
    have hh := (closedTwoPrime_first_spectrum p q hpq k hp.1 hp.2.2.1 hp.1.le ha hd had).mp (H u hu).2
    dsimp [u,frontierPoint] at hh
    linarith
  · intro H u hu
    have hp := fixedFiber_proper x u hu
    have hmin : (7/10:ℝ)≤u.1 := by
      have hx := x.property
      simp only [fixedFiber,Set.mem_insert_iff,Set.mem_singleton_iff] at hu
      rcases hu with rfl|rfl|rfl <;> dsimp [frontierPoint] <;> linarith [hx.2]
    exact ⟨universalClose_closed _,(closedTwoPrime_first_spectrum p q hpq k hp.1 hp.2.2.1 hp.1.le ha hd had).mpr (H.trans_le hmin)⟩

theorem fiber_second_exact (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (x : FiberParameter) (k a d : Nat) (ha : 0<a) (hd : 0<d) (had : a<d) :
    fiberTheory p q x (universalClose (guardedNativeGrant a d (q^(k+1)))) ↔ rate a d<1/4 := by
  constructor
  · intro H
    let u := frontierPoint (1/4)
    have hu : u∈fixedFiber x := by simp [u,fixedFiber]
    have hp := fixedFiber_proper x u hu
    exact (closedTwoPrime_second_spectrum p q hpq k hp.2.1 hp.2.2.2 hp.2.1.le ha hd had).mp (H u hu).2
  · intro H u hu
    have hp := fixedFiber_proper x u hu
    have hmin : (1/4:ℝ)≤u.2 := by
      have hx := x.property
      simp only [fixedFiber,Set.mem_insert_iff,Set.mem_singleton_iff] at hu
      rcases hu with rfl|rfl|rfl <;> dsimp [frontierPoint] <;> linarith [hx.1]
    exact ⟨universalClose_closed _,(closedTwoPrime_second_spectrum p q hpq k hp.2.1 hp.2.2.2 hp.2.1.le ha hd had).mpr (H.trans_le hmin)⟩

/-- Exact continuum cardinality of actual distinct compact-family
    deductive theories, all having precisely the same p and q
    prime-power spectra (the fixed endpoint minima above). -/
theorem fixedFiber_continuum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Cardinal.mk (Set.range (fiberTheory p q))=Cardinal.continuum := by
  rw [Cardinal.mk_range_eq (fiberTheory p q) (fiberTheory_injective p q hpq)]
  exact Cardinal.mk_Ioo_real (by norm_num : (1/4:ℝ)<3/10)

theorem fixedFiber_nonEffective (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Cardinal.mk (Set.range (fiberTheory p q)\effectiveSyntactic : Set Theory)=Cardinal.continuum :=
  continuum_minus_countable _ _ (fixedFiber_continuum p q hpq) effectiveSyntactic_countable

#print axioms fixedFiber_compact
#print axioms fixedFiber_proper
#print axioms frontierPoint_dominates_eq
#print axioms fiberTheory_order
#print axioms fiberTheory_injective
#print axioms fiber_first_exact
#print axioms fiber_second_exact
#print axioms fixedFiber_continuum
#print axioms fixedFiber_nonEffective
end
end ATG.GuardedResourcePrograms
