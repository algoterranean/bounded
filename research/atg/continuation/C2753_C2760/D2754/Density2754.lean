import TwoLayer2754
import Mathlib.Data.Fintype.Card
namespace D2754
open Finset Classical
noncomputable section
variable {Seed Target F W : Type} [Fintype Seed] [Fintype Target] [DecidableEq Target]

def accepted (Q:NativeQuery Seed Target F W) (g:F→W) : Finset Target :=
  univ.filter (innerAccept Q g)
def acceptedSeed (Q:NativeQuery Seed Target F W) (g:F→W) : Finset Seed :=
  univ.filter (fun s=>innerAccept Q g (Q.eval s))

theorem uniform_success_bound (Q:NativeQuery Seed Target F W) (g:F→W) :
    (accepted Q g).card≤Fintype.card Seed := by
  have hs : accepted Q g ⊆ (univ : Finset Seed).image Q.eval := by
    intro y hy
    have h := (Finset.mem_filter.mp hy).2
    obtain ⟨s,hs⟩ := (Q.exists_val y).mp ⟨g (Q.raw y),h⟩
    exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,hs⟩
  exact (Finset.card_le_card hs).trans (by simpa using
    (Finset.card_image_le (s:=(univ:Finset Seed)) (f:=Q.eval)))

-- Multiply the exact acceptance probabilities by the two finite
-- domain sizes. The security premise itself is external.
theorem generated_success_bound (Q:NativeQuery Seed Target F W) (g:F→W)
    (K:Nat)
    (h:(acceptedSeed Q g).card*Fintype.card Target ≤
      (accepted Q g).card*Fintype.card Seed+K) :
    (acceptedSeed Q g).card*Fintype.card Target ≤
      Fintype.card Seed*Fintype.card Seed+K := by
  exact h.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (uniform_success_bound Q g)) _)

theorem onebit_generated_success_bound (Q:NativeQuery Seed Target F W) (g:F→W)
    (hN:0<Fintype.card Seed) (hst:Fintype.card Target=2*Fintype.card Seed)
    (e:Nat)
    (h:(acceptedSeed Q g).card*Fintype.card Target ≤
      (accepted Q g).card*Fintype.card Seed+e*Fintype.card Seed) :
    2*(acceptedSeed Q g).card ≤ Fintype.card Seed+e := by
  have hh := generated_success_bound Q g _ h
  rw [hst] at hh
  have hleft : (acceptedSeed Q g).card*(2*Fintype.card Seed)=
      (2*(acceptedSeed Q g).card)*Fintype.card Seed := by ac_rfl
  rw [hleft,←Nat.add_mul] at hh
  exact Nat.le_of_mul_le_mul_right hh hN

#print axioms uniform_success_bound
#print axioms generated_success_bound
#print axioms onebit_generated_success_bound
end
end D2754
