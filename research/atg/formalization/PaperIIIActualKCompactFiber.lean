import PaperIIIActualKCompactPresentation
import GuardedCantorFiberSpectra
import GuardedCantorFiberSufficiency

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms ATGPaperIII
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
open Set
open scoped Cardinal
noncomputable section

theorem Kcantor_proper (S:Set Nat) : ∀ u∈cantorFiber S,KProper u := by
  intro u hu
  have hm:=cantorFiber_minima S u hu
  obtain ⟨x,rfl⟩:=cantorFiber_frontier S u hu
  simp only [frontierPoint] at hm
  unfold KProper frontierPoint
  dsimp
  exact ⟨by linarith [hm.2],by linarith [hm.1],by linarith [hm.2]⟩

def KcantorTheory (p:Nat) (S:Set Nat) : Theory := KCompactCommon p (cantorFiber S)

theorem Kcantor_order (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S T:Set Nat) : Incl (KcantorTheory p S) (KcantorTheory p T) ↔ T⊆S := by
  constructor
  · intro H n hn
    obtain ⟨u,hu,hd⟩:=((KCompact_order p q hpq (cantorFiber S) (cantorFiber T)
      (cantorFiber_compact S) (Kcantor_proper S) (Kcantor_proper T)).mp H)
      (frontierPoint (fiberIndex n)) ((cantorFiber_point T n).mpr hn)
    obtain ⟨x,rfl⟩:=cantorFiber_frontier S u hu
    have he:=frontierPoint_dominates_eq hd
    subst x
    exact (cantorFiber_point S n).mp hu
  · intro he z hz u hu
    apply hz u
    rcases hu with h|⟨x,⟨n,hn,rfl⟩,rfl⟩
    · exact Or.inl h
    · exact (cantorFiber_point S n).mpr (he hn)

theorem Kcantor_injective (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    Function.Injective (KcantorTheory p) := by
  intro S T h
  apply Set.Subset.antisymm
  · exact (Kcantor_order p q hpq T S).mp (by rw [h];exact fun _ h=>h)
  · exact (Kcantor_order p q hpq S T).mp (by rw [h];exact fun _ h=>h)

theorem Kcantor_continuum (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    Cardinal.mk (Set.range (KcantorTheory p))=Cardinal.continuum := by
  rw [Cardinal.mk_range_eq _ (Kcantor_injective p q hpq)]
  exact Cardinal.mk_set_nat

theorem Kcantor_nonEffective (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    Cardinal.mk (Set.range (KcantorTheory p)\effectiveSyntactic : Set Theory)=Cardinal.continuum :=
  continuum_minus_countable _ _ (Kcantor_continuum p q hpq) effectiveSyntactic_countable

theorem KClose_iff (T:Theory) (z:FullFormula) : Provable T (universalClose z) ↔ Provable T z := by
  constructor
  · intro H
    apply (literal_complete _ _).mpr
    intro M HM n s
    exact universalClose_elim M z n n s s (theorem_sound H M HM n s)
  · exact universalClose_provable _

theorem Kcantor_H_exact (p:Nat) [Fact p.Prime] (S:Set Nat) (k a d:Nat)
    (ha:0<a) (hd:0<d) (had:a<d) :
    KcantorTheory p S (universalClose (guardedNativeGrant a d (p^(k+1)))) ↔ rate a d<7/10 := by
  constructor
  · intro H
    let u:=frontierPoint (3/10)
    have hu:u∈cantorFiber S:=cantorFiber_endpoint_hi S
    have hp:=Kcantor_proper S u hu
    have hh:=(actualK_power_spectrum p k hp.1 hp.2.1 hp.2.2 ha hd had).mp
      ((KClose_iff _ _).mp (H u hu).2)
    dsimp [u,frontierPoint] at hh
    linarith
  · intro H u hu
    have hp:=Kcantor_proper S u hu
    exact ⟨universalClose_closed _,(KClose_iff _ _).mpr
      ((actualK_power_spectrum p k hp.1 hp.2.1 hp.2.2 ha hd had).mpr
        (H.trans_le (cantorFiber_minima S u hu).1))⟩

theorem Kcantor_B_exact (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) (a d:Nat) (ha:0<a) (hd:0<d) (had:a<d) :
    KcantorTheory p S (universalClose (BGrant a d)) ↔ rate a d<1/4 := by
  constructor
  · intro H
    let u:=frontierPoint (1/4)
    have hu:u∈cantorFiber S:=cantorFiber_endpoint_lo S
    have hp:=Kcantor_proper S u hu
    exact (actualK_B_spectrum p q hpq hp.1 hp.2.1 hp.2.2 ha hd had).mp
      ((KClose_iff _ _).mp (H u hu).2)
  · intro H u hu
    have hp:=Kcantor_proper S u hu
    exact ⟨universalClose_closed _,(KClose_iff _ _).mpr
      ((actualK_B_spectrum p q hpq hp.1 hp.2.1 hp.2.2 ha hd had).mpr
        (H.trans_le (cantorFiber_minima S u hu).2))⟩

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.Kcantor_proper
#print axioms ATGPaperIIIActualMixedCut.Kcantor_order
#print axioms ATGPaperIIIActualMixedCut.Kcantor_injective
#print axioms ATGPaperIIIActualMixedCut.Kcantor_continuum
#print axioms ATGPaperIIIActualMixedCut.Kcantor_nonEffective
#print axioms ATGPaperIIIActualMixedCut.KClose_iff
#print axioms ATGPaperIIIActualMixedCut.Kcantor_H_exact
#print axioms ATGPaperIIIActualMixedCut.Kcantor_B_exact
