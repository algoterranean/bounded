import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic

namespace FiberQueries2655

inductive Tree (W : Type) where
  | leaf : List W → Tree W
  | ask : (W → Bool) → Tree W → Tree W → Tree W

def reply {W : Type} : Tree W → W → List W
  | .leaf out,_ => out
  | .ask q a b,w => if q w then reply a w else reply b w

def allOutputs {W : Type} : Tree W → List W
  | .leaf out => out
  | .ask _ a b => allOutputs a ++ allOutputs b

def paid {W : Type} (cap : Nat) : Nat → Tree W → Prop
  | _,.leaf out => out.length ≤ cap
  | 0,.ask _ _ _ => False
  | d+1,.ask _ a b => paid cap d a ∧ paid cap d b

theorem reply_mem_outputs {W : Type} (w v : W) (tree : Tree W)
    (h : v ∈ reply tree w) : v ∈ allOutputs tree := by
  induction tree with
  | leaf out => exact h
  | ask q a b ihA ihB =>
    simp only [reply] at h
    simp only [allOutputs,List.mem_append]
    split at h
    · exact Or.inl (ihA h)
    · exact Or.inr (ihB h)

theorem output_bound {W : Type} (tree : Tree W) (cap d : Nat)
    (h : paid cap d tree) : (allOutputs tree).length ≤ cap*2^d := by
  induction tree generalizing d with
  | leaf out =>
    have hh : out.length ≤ cap := by cases d <;> exact h
    change out.length ≤ cap*2^d
    have h₁ : 1 ≤ 2^d := Nat.two_pow_pos d
    exact le_trans hh (by simpa using Nat.mul_le_mul_left cap h₁)
  | ask q a b ihA ihB =>
    cases d with
    | zero => exact False.elim h
    | succ d =>
      obtain ⟨ha,hb⟩ := h
      simp only [allOutputs,List.length_append,Nat.pow_succ]
      rw [← Nat.mul_assoc]
      have h₁ := ihA d ha
      have h₂ := ihB d hb
      omega

theorem reconstruction_count {W : Type} [Fintype W] [DecidableEq W]
    (tree : Tree W) (cap d : Nat) (h : paid cap d tree)
    (good : Finset W) (recover : ∀ w ∈ good, w ∈ reply tree w) :
    good.card ≤ cap*2^d := by
  have hsub : good ⊆ (allOutputs tree).toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (reply_mem_outputs w w tree (recover w hw))
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (List.toFinset_card_le _) (output_bound tree cap d h))

/-- Recovering a prescribed fraction of the actual hidden completions,
not merely finding SOME satisfying completion, costs information. -/
theorem mixed_fraction_budget {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (tree : Tree W) (cap d k j a b : Nat) (h : paid cap d tree)
    (good : Finset W) (recover : ∀ w ∈ good, w ∈ reply tree w)
    (h₂ : 2^k ∣ Fintype.card W) (h₃ : 3^j ∣ Fintype.card W)
    (fraction : a*Fintype.card W ≤ b*good.card) :
    a*(2^k*3^j) ≤ b*(cap*2^d) := by
  have hc : Nat.Coprime 2 3 := by decide
  have hd := ((hc.pow_left k).pow_right j).mul_dvd_of_dvd_of_dvd h₂ h₃
  have hc' := Nat.le_of_dvd (Fintype.card_pos : 0 < Fintype.card W) hd
  have hsize := reconstruction_count tree cap d h good recover
  exact le_trans (Nat.mul_le_mul_left a hc') (le_trans fraction (Nat.mul_le_mul_left b hsize))

#print axioms reply_mem_outputs
#print axioms output_bound
#print axioms reconstruction_count
#print axioms mixed_fraction_budget
end FiberQueries2655
