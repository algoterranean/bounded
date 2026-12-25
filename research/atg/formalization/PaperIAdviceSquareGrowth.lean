import PaperIAdviceTheory
import GuardedSquareSeed

/-! The exact square-scale advice seed really has polynomially bounded
named objects and consumes every eventual standard time envelope. -/
set_option maxHeartbeats 1000000
namespace PaperI.AdviceSquareGrowth
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceUniversal
open ATG.GuardedSquareSeed ATG.GuardedAdviceAppointment ATG.GuardedAdviceEncoding
open PaperI.AdviceTheory PaperI.AdviceGrant PaperI.SubpowerAvoidance
noncomputable section

theorem square_hull_growth (p : Nat) (H : Nat→Nat) {q : Nat}
    (x : Nat→SGen q) (ts : Nat→List Nat)
    (hx : ∀ i,i≤budget (x i)) (ha : ∀ i j,(ts i).getD j 0≤time (x i)) :
    HullGrowth (sqSeed p H x ts) := by
  apply hull_growth
  · intro k
    apply (eventually_above (26*k+q+5)).mono
    intro i hi
    have hb : 26*k+q+5≤budget (x i) := (Nat.le_of_lt hi).trans (hx i)
    have h := subpower_pack_fit q k (budget (x i)) hb
    have hlen : (x i).val.2.length=2^(budget (x i))+q := by simpa [budget] using (x i).property
    change packSize (x i).val.2.length k≤2^(2*budget (x i))+2
    rwa [hlen]
  · exact Filter.Eventually.of_forall ha

theorem square_time_cap (p : Nat) (H : Nat→Nat) {q : Nat}
    (x : Nat→SGen q) (ts : Nat→List Nat)
    (hx : ∀ i,i≤budget (x i)) (f : Nat→Nat)
    (h : ∀ d,∃ t₀,∀ t≥t₀,f ((2^(2*t)+2)^d)≤H (2^(2*t))) :
    ∀ d,∀ᶠ i in (U : Filter Nat),
      f (((sqSeed p H x ts).host i+2)^d)≤(sqSeed p H x ts).cap ((sqSeed p H x ts).host i) := by
  intro d
  obtain ⟨t₀,ht₀⟩:=h d
  apply (eventually_above t₀).mono
  intro i hi
  exact ht₀ (budget (x i)) ((Nat.le_of_lt hi).trans (hx i))

theorem square_adequate (p : Nat) (H : Nat→Nat) {q : Nat}
    (x : Nat→SGen q) (ts : Nat→List Nat)
    (hx : ∀ i,i≤budget (x i)) (ha : ∀ i j,(ts i).getD j 0≤time (x i))
    (g : Formula) (f : Nat→Nat) (hf : TimeEnvelope g f)
    (hc : ∀ d,∃ t₀,∀ t≥t₀,f ((2^(2*t)+2)^d)≤H (2^(2*t))) :
    CapAdequate (sqSeed p H x ts) g :=
  adequate_of_envelope _ (square_hull_growth p H x ts hx ha) g f hf
    (square_time_cap p H x ts hx f hc)

#print axioms square_hull_growth
#print axioms square_time_cap
#print axioms square_adequate
end
end PaperI.AdviceSquareGrowth
