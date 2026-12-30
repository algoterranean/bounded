import FullNumericAdvice
import Mathlib.Data.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Every represented sequence has one fixed finite recipe tree with
explicitly polynomially many values at each unary seed. Roster generation
depends only on the fixed recipe and seed, not on which advice sequence
happens to be chosen. Actual native program compilation remains separate. -/
namespace ATG.AdviceNative2431
open ATG.BinaryPVFormation Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

inductive RecipeTree where
  | seed
  | advice (k : Nat)
  | formed {n : Nat} (c : Code n) (r : Fin n → RecipeTree)

def recipeExponent : RecipeTree → Nat
  | .seed => 0
  | .advice k => k+1
  | .formed _ r => ∑ j, recipeExponent (r j)

def roster (m : Nat) : RecipeTree → Finset Nat
  | .seed => {seed m}
  | .advice k => Finset.range ((m+2)^k+1)
  | @RecipeTree.formed n c r =>
      (Finset.univ.pi (fun j : Fin n => roster m (r j))).image
        (fun a => evalCode c (fun j => a j (Finset.mem_univ j)))

theorem roster_formed_mem {n : Nat} (m : Nat) (c : Code n)
    (r : Fin n → RecipeTree) (a : Fin n → Nat) (h : ∀ j, a j ∈ roster m (r j)) :
      evalCode c a ∈ roster m (.formed c r) := by
  unfold roster
  apply Finset.mem_image.mpr
  refine ⟨fun j _ => a j, ?_,rfl⟩
  exact Finset.mem_pi.mpr (fun j _ => h j)

theorem roster_card (m : Nat) : ∀ r : RecipeTree,
    (roster m r).card ≤ (m+2)^(recipeExponent r)
  | .seed => by simp [roster,recipeExponent]
  | .advice k => by
    rw [roster,Finset.card_range,recipeExponent,Nat.pow_succ]
    have h : 1 ≤ (m+2)^k := Nat.one_le_pow _ _ (by omega)
    calc
      (m+2)^k+1 ≤ (m+2)^k*2 := by omega
      _ ≤ (m+2)^k*(m+2) := Nat.mul_le_mul_left _ (by omega)
  | .formed c r => by
    rw [roster, recipeExponent]
    apply Finset.card_image_le.trans
    rw [Finset.card_pi]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun j _ => roster_card m (r j))

theorem core_roster {s : Seq} (h : CoreRep s) :
    ∃ r : RecipeTree, ∀ m, s m ∈ roster m r := by
  induction h with
  | seed => exact ⟨.seed,fun _ => by simp [roster]⟩
  | advice x h =>
    obtain ⟨k,hk⟩ := h
    exact ⟨.advice k,fun m => Finset.mem_range.mpr (Nat.lt_succ_of_le (hk m))⟩
  | formed c r hr ih =>
    choose t ht using ih
    exact ⟨.formed c t,fun m => roster_formed_mem m c t _ (fun j => ht j m)⟩

theorem represented_roster (U : Ultrafilter Nat) {s : Seq} (h : represented U s) :
    ∃ r : RecipeTree, (∀ᶠ m in (U : Filter Nat), s m ∈ roster m r) ∧
      ∀ m, (roster m r).card ≤ (m+2)^(recipeExponent r) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨r,hr⟩ := core_roster ha
  exact ⟨r,he.mono (fun m he => he ▸ hr m),fun m => roster_card m r⟩

#print axioms roster_formed_mem
#print axioms roster_card
#print axioms core_roster
#print axioms represented_roster
end
end ATG.AdviceNative2431
