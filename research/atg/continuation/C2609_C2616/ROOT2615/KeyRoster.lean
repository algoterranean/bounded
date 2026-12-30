import KeyHull
import Mathlib.Data.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ATG.KeyedNative2615
open ATG.AdviceNative2431 ATG.BinaryPVFormation Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

inductive Recipe where
  | seed
  | key
  | advice (k : Nat)
  | formed {n : Nat} (c : Code n) (r : Fin n → Recipe)

def exponent : Recipe → Nat
  | .seed => 0
  | .key => 0
  | .advice k => k+1
  | .formed _ r => ∑ j, exponent (r j)

/-- The whole key is one read-only fixed parameter at a coordinate, not
a freely chosen polynomial-bit advice slot. -/
def roster (m key : Nat) : Recipe → Finset Nat
  | .seed => {seed m}
  | .key => {key}
  | .advice k => Finset.range ((m+2)^k+1)
  | @Recipe.formed n c r =>
      (Finset.univ.pi (fun j : Fin n => roster m key (r j))).image
        (fun a => evalCode c (fun j => a j (Finset.mem_univ j)))

theorem formed_mem {n : Nat} (m key : Nat) (c : Code n) (r : Fin n → Recipe)
    (a : Fin n → Nat) (h : ∀ j, a j ∈ roster m key (r j)) :
    evalCode c a ∈ roster m key (.formed c r) := by
  unfold roster
  apply Finset.mem_image.mpr
  refine ⟨fun j _ => a j, ?_,rfl⟩
  exact Finset.mem_pi.mpr (fun j _ => h j)

theorem roster_card (m key : Nat) : ∀ r : Recipe,
    (roster m key r).card ≤ (m+2)^(exponent r)
  | .seed => by simp [roster,exponent]
  | .key => by simp [roster,exponent]
  | .advice k => by
    rw [roster,Finset.card_range,exponent,Nat.pow_succ]
    have h : 1 ≤ (m+2)^k := Nat.one_le_pow _ _ (by omega)
    calc
      (m+2)^k+1 ≤ (m+2)^k*2 := by omega
      _ ≤ (m+2)^k*(m+2) := Nat.mul_le_mul_left _ (by omega)
  | .formed c r => by
    rw [roster, exponent]
    apply Finset.card_image_le.trans
    rw [Finset.card_pi]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun j _ => roster_card m key (r j))

theorem core_roster {key s : Seq} (h : Core key s) :
    ∃ r : Recipe, ∀ m, s m ∈ roster m (key m) r := by
  induction h with
  | seed => exact ⟨.seed,fun _ => by simp [roster]⟩
  | key => exact ⟨.key,fun _ => by simp [roster]⟩
  | advice x h =>
    obtain ⟨k,hk⟩ := h
    exact ⟨.advice k,fun m => Finset.mem_range.mpr (Nat.lt_succ_of_le (hk m))⟩
  | formed c r hr ih =>
    choose t ht using ih
    exact ⟨.formed c t,fun m => formed_mem m (key m) c t _ (fun j => ht j m)⟩

theorem represented_key_roster (key : Seq) (U : Ultrafilter Nat) {s : Seq}
    (h : Rep key U s) :
    ∃ r : Recipe, (∀ᶠ m in (U : Filter Nat), s m ∈ roster m (key m) r) ∧
      ∀ m k, (roster m k r).card ≤ (m+2)^(exponent r) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨r,hr⟩ := core_roster ha
  exact ⟨r,he.mono (fun m e => e ▸ hr m),fun m k => roster_card m k r⟩

#print axioms formed_mem
#print axioms roster_card
#print axioms core_roster
#print axioms represented_key_roster
end
end ATG.KeyedNative2615
