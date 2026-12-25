import PNP.Intuitionistic.FeasibleTerms
import PNP.Complexity.SuccinctClockWitness

/-! Polynomial output lengths for the actual typed program language.

The logical relation is on families indexed by a numeric parameter. At base
type their binary lengths have polynomial bounds in the parameter's binary
length. At arrow types they preserve related families. This handles arbitrary
higher-type intermediate terms without a normalization theorem or a universal
evaluator. Only output length, not a running-time bound, is claimed.
-/
namespace PNP.Intuitionistic

theorem lt_two_pow_bitLength (n : Nat) : n < 2 ^ bitLength n := by
  by_cases h : n = 0
  · subst n; decide
  · simpa [bitLength, h] using (Nat.lt_log2_self (n := n))

theorem bitLength_le_of_lt_pow {n k : Nat} (h : n < 2 ^ k) : bitLength n ≤ k := by
  by_cases hz : n = 0
  · simp [bitLength, hz]
  · have := (Nat.log2_lt hz).mpr h
    simp only [bitLength, if_neg hz]
    omega

theorem bitLength_le_self (n : Nat) : bitLength n ≤ n :=
  bitLength_le_of_lt_pow Nat.lt_two_pow_self

theorem bitLength_add_le (m n : Nat) :
    bitLength (m + n) ≤ bitLength m + bitLength n + 1 := by
  apply bitLength_le_of_lt_pow
  have hm := lt_two_pow_bitLength m
  have hn := lt_two_pow_bitLength n
  have hmp : 2 ^ bitLength m ≤ 2 ^ (bitLength m + bitLength n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hnp : 2 ^ bitLength n ≤ 2 ^ (bitLength m + bitLength n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ]
  omega

theorem bitLength_mul_le (m n : Nat) :
    bitLength (m * n) ≤ bitLength m + bitLength n := by
  apply bitLength_le_of_lt_pow
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (lt_two_pow_bitLength m) (lt_two_pow_bitLength n)

theorem bitLength_two_pow (n : Nat) : bitLength (2 ^ n) = n + 1 := by
  simp [bitLength, Nat.log2_two_pow]

theorem lengthClip_length (v b : Nat) : bitLength (lengthClip v b) ≤ bitLength b := by
  unfold lengthClip
  split <;> simp_all

theorem limitedRec_length (b : Nat) (F : Nat → Nat → Nat) (t : Nat → Nat) (n : Nat) :
    bitLength (limitedRec b F t n) ≤ bitLength b + bitLength (t n) := by
  by_cases hn : n = 0
  · subst n; rw [limitedRec_zero]; omega
  · rw [limitedRec_pos b F t n hn]
    exact Nat.le_trans (lengthClip_length _ _) (Nat.le_add_left _ _)

namespace LengthRelation

/-- A bound on numeric families; this is also used for bounds on lengths. -/
def Poly (f : Nat → Nat) : Prop :=
  ∃ C d : Nat, ∀ k, f k ≤ C * (Nat.log2 k + 2) ^ d

theorem Poly.const (c : Nat) : Poly (fun _ => c) := ⟨c, 0, by simp⟩

theorem Poly.mono {f g : Nat → Nat} (hg : Poly g) (h : ∀ k, f k ≤ g k) : Poly f := by
  obtain ⟨C, d, hd⟩ := hg
  exact ⟨C, d, fun k => Nat.le_trans (h k) (hd k)⟩

theorem Poly.add {f g : Nat → Nat} (hf : Poly f) (hg : Poly g) :
    Poly (fun k => f k + g k) := by
  obtain ⟨C, d, hd⟩ := hf
  obtain ⟨E, j, hj⟩ := hg
  refine ⟨C + E, d + j, fun k => ?_⟩
  have hbase : 1 ≤ Nat.log2 k + 2 := by omega
  have h₁ := Nat.pow_le_pow_right hbase (show d ≤ d + j by omega)
  have h₂ := Nat.pow_le_pow_right hbase (show j ≤ d + j by omega)
  calc
    f k + g k ≤ C * (Nat.log2 k + 2) ^ (d + j) + E * (Nat.log2 k + 2) ^ (d + j) :=
      Nat.add_le_add (Nat.le_trans (hd k) (Nat.mul_le_mul_left C h₁))
        (Nat.le_trans (hj k) (Nat.mul_le_mul_left E h₂))
    _ = _ := (Nat.add_mul ..).symm

theorem Poly.mul {f g : Nat → Nat} (hf : Poly f) (hg : Poly g) :
    Poly (fun k => f k * g k) := by
  obtain ⟨C, d, hd⟩ := hf
  obtain ⟨E, j, hj⟩ := hg
  refine ⟨C * E, d + j, fun k => ?_⟩
  calc
    f k * g k ≤ (C * (Nat.log2 k + 2) ^ d) * (E * (Nat.log2 k + 2) ^ j) :=
      Nat.mul_le_mul (hd k) (hj k)
    _ = _ := by simp [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm]

def Rel : (a : Ty) → (Nat → a.Val) → Prop
  | .nat, f => Poly (fun k => bitLength (f k))
  | .unit, _ => True
  | .prod a b, f => Rel a (fun k => (f k).1) ∧ Rel b (fun k => (f k).2)
  | .arr a b, f => ∀ x, Rel a x → Rel b (fun k => f k (x k))

/-- Pointwise branch selection need not itself be feasible: the two bounds
already bound either branch, at every finite type. -/
theorem Rel.select {a : Ty} (c : Nat → Nat) (f g : Nat → a.Val)
    (hf : Rel a f) (hg : Rel a g) : Rel a (fun k => if c k = 0 then f k else g k) := by
  induction a with
  | nat =>
      apply (Poly.add hf hg).mono
      intro k
      dsimp
      split <;> omega
  | unit => trivial
  | prod a b iha ihb =>
      constructor
      · simpa only [Rel, apply_ite] using iha (fun k => (f k).1)
          (fun k => (g k).1) hf.1 hg.1
      · simpa only [Rel, apply_ite] using ihb (fun k => (f k).2)
          (fun k => (g k).2) hf.2 hg.2
  | arr a b _ ihb =>
      intro x hx
      have he : (fun k => (if c k = 0 then f k else g k) (x k)) =
          (fun k => if c k = 0 then f k (x k) else g k (x k)) := by
        funext k
        split <;> rfl
      rw [he]
      exact ihb _ _ (hf x hx) (hg x hx)

theorem prim_related {a : Ty} (p : Prim a) : Rel a (fun _ => p.eval) := by
  cases p with
  | add =>
      intro x hx y hy
      exact ((Poly.add hx hy).add (Poly.const 1)).mono
        (fun k => bitLength_add_le (x k) (y k))
  | mul =>
      intro x hx y hy
      exact (Poly.add hx hy).mono (fun k => bitLength_mul_le (x k) (y k))
  | min =>
      intro x hx y _
      exact hx.mono (fun k => bitLength_mono (Nat.min_le_left (x k) (y k)))
  | half =>
      intro x hx
      exact hx.mono (fun k => bitLength_mono (Nat.div_le_self (x k) 2))
  | len =>
      intro x hx
      exact hx.mono (fun k => bitLength_le_self (bitLength (x k)))
  | smash =>
      intro x hx y hy
      exact ((Poly.mul hx hy).add (Poly.const 1)).mono
        (fun k => Nat.le_of_eq (bitLength_two_pow _))
  | equal =>
      intro x _ y _
      apply (Poly.const 1).mono
      intro k
      change bitLength (if x k = y k then 0 else 1) ≤ 1
      split <;> decide
  | le =>
      intro x _ y _
      apply (Poly.const 1).mono
      intro k
      change bitLength (if x k ≤ y k then 0 else 1) ≤ 1
      split <;> decide
  | lrec =>
      intro b hb F _ t ht n hn
      exact (Poly.add hb (ht n hn)).mono
        (fun k => limitedRec_length (b k) (F k) (t k) (n k))
  | search =>
      intro p _ b hb
      exact ((hb.add (Poly.const (bitLength 1))).add (Poly.const 1)).mono
        (fun k => Nat.le_trans (bitLength_mono (boundedSearch_le (p k) (b k)))
          (bitLength_add_le (b k) 1))

theorem eval_related {Γ : List Ty} {a : Ty} (t : Term Γ a) (ρ : Nat → Env Γ)
    (hρ : ∀ {b} (v : Var Γ b), Rel b (fun k => ρ k v)) :
    Rel a (fun k => t.eval (ρ k)) := by
  induction t with
  | var v => exact hρ v
  | num n => exact Poly.const (bitLength n)
  | unit => trivial
  | prim p => exact prim_related p
  | pair s t ihs iht => exact ⟨ihs ρ hρ, iht ρ hρ⟩
  | fst t ih => exact (ih ρ hρ).1
  | snd t ih => exact (ih ρ hρ).2
  | app f t ihf iht => exact ihf ρ hρ _ (iht ρ hρ)
  | cond c s t _ ihs iht => exact Rel.select _ _ _ (ihs ρ hρ) (iht ρ hρ)
  | lam t ih =>
      intro x hx
      apply ih (fun k => Env.cons (x k) (ρ k))
      intro b v
      cases v with
      | here => exact hx
      | there v => exact hρ v

theorem identity_related : Rel .nat (fun k => k) := by
  refine ⟨1, 1, fun k => ?_⟩
  simp only [Nat.pow_one, Nat.one_mul]
  unfold bitLength
  split <;> omega

end LengthRelation

/-- The exact output-length property needed by the succinct-clock argument.
There are no complexity, normalization, or soundness hypotheses. -/
theorem firstOrder_polynomialLength (f : H (.arr .nat .nat)) :
    PNP.Complexity.SuccinctClockWitness.PolynomialLengthBound bitLength f.val := by
  obtain ⟨t, ht⟩ := f.property
  have hr := LengthRelation.eval_related t (fun _ => Env.nil) (fun v => nomatch v)
  have hb := hr (fun k => k) LengthRelation.identity_related
  change LengthRelation.Poly (fun k => bitLength (t.eval Env.nil k)) at hb
  rw [ht] at hb
  exact LengthRelation.Poly.add hb (LengthRelation.Poly.const 1)

end PNP.Intuitionistic
