import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Z2747

variable {F P A : Type}
variable (eligible : F → Prop) (falsifier : F → A → Prop) (accept : F → P → Prop)

def Taut (falsifier : F → A → Prop) (f : F) :=
  ∀ w, ¬ falsifier f w

def Good (eligible : F → Prop) (falsifier : F → A → Prop) (accept : F → P → Prop) :=
  ∀ f, eligible f → (Taut falsifier f ↔ ∃ p, accept f p)

inductive Proposal (F P A : Type) where
  | incomplete : F → Proposal F P A
  | forge : F → P → A → Proposal F P A

def Matrix (eligible : F → Prop) (falsifier : F → A → Prop)
    (accept : F → P → Prop) (u : Proposal F P A) (q : P) (b : A) : Prop :=
  match u with
  | .incomplete f => eligible f ∧ ¬ falsifier f b ∧ ¬ accept f q
  | .forge f p w => eligible f ∧ falsifier f w ∧ accept f p

def Forgery (eligible : F → Prop) (falsifier : F → A → Prop)
    (accept : F → P → Prop) (u : Proposal F P A) : Prop :=
  match u with
  | .incomplete _ => False
  | .forge f p w => eligible f ∧ falsifier f w ∧ accept f p

theorem bad_signed [Nonempty P] [Nonempty A] :
    ¬ Good eligible falsifier accept ↔
      ∃ u : Proposal F P A, ∀ q b, Matrix eligible falsifier accept u q b := by
  classical
  constructor
  · intro h
    have hex : ∃ f, eligible f ∧ ¬(Taut falsifier f ↔ ∃ p, accept f p) := by
      by_contra hn
      apply h
      intro f hf
      by_contra hbad
      exact hn ⟨f,hf,hbad⟩
    obtain ⟨f,hf,hbad⟩ := hex
    by_cases ht : Taut falsifier f
    · have hn : ¬ ∃ p, accept f p := fun hp => hbad ⟨fun _ => hp, fun _ => ht⟩
      exact ⟨.incomplete f, fun q b => ⟨hf, ht b, fun hq => hn ⟨q,hq⟩⟩⟩
    · have hp : ∃ p, accept f p := by
        by_contra hh
        exact hbad ⟨fun h => (ht h).elim, fun h => (hh h).elim⟩
      obtain ⟨p,hp⟩ := hp
      have hw : ∃ w, falsifier f w := by
        by_contra hn
        exact ht (fun w h => hn ⟨w,h⟩)
      obtain ⟨w,hw⟩ := hw
      exact ⟨.forge f p w, fun _ _ => ⟨hf,hw,hp⟩⟩
  · rintro ⟨u,h⟩ good
    let q := Classical.choice (inferInstance : Nonempty P)
    let b := Classical.choice (inferInstance : Nonempty A)
    cases u with
    | incomplete f =>
      have hf : eligible f := (h q b).1
      have ht : Taut falsifier f := fun w => (h q w).2.1
      obtain ⟨p,hp⟩ := (good f hf).mp ht
      exact (h p b).2.2 hp
    | forge f p w =>
      have hf : eligible f := (h q b).1
      have hw := (h q b).2.1
      have hp := (h q b).2.2
      exact (good f hf).mpr ⟨p,hp⟩ w hw

theorem honest_teacher [Nonempty P] [Nonempty A]
    (complete : ∀ f, Taut falsifier f → ∃ p, accept f p)
    (u : Proposal F P A) :
    Forgery eligible falsifier accept u ∨ ∃ q b, ¬ Matrix eligible falsifier accept u q b := by
  classical
  let q0 := Classical.choice (inferInstance : Nonempty P)
  let b0 := Classical.choice (inferInstance : Nonempty A)
  cases u with
  | incomplete f =>
    right
    by_cases ht : Taut falsifier f
    · obtain ⟨p,hp⟩ := complete f ht
      refine ⟨p,b0,?_⟩
      exact fun h => h.2.2 hp
    · have hw : ∃ w, falsifier f w := by
        by_contra hn
        exact ht (fun w h => hn ⟨w,h⟩)
      obtain ⟨w,hw⟩ := hw
      exact ⟨q0,w,fun h => h.2.1 hw⟩
  | forge f p w =>
    by_cases h : eligible f ∧ falsifier f w ∧ accept f p
    · exact Or.inl h
    · exact Or.inr ⟨q0,b0,h⟩

theorem terminal_must_forge [Nonempty P] [Nonempty A]
    (complete : ∀ f, Taut falsifier f → ∃ p, accept f p)
    (u : Proposal F P A) (h : ∀ q b, Matrix eligible falsifier accept u q b) :
    Forgery eligible falsifier accept u := by
  rcases honest_teacher eligible falsifier accept complete u with h' | ⟨q,b,h'⟩
  · exact h'
  · exact (h' (h q b)).elim

theorem smooth_exp (C n c : ℕ) :
    (2:ℕ)^((C*n)^c) = ((2:ℕ)^(n^c))^(C^c) := by
  rw [mul_pow, mul_comm (C^c), pow_mul]

theorem linear_query_budget {C a n m : ℕ}
    (ha : a ≤ n) (hm : m ≤ C*a) : m ≤ C*n :=
  hm.trans (Nat.mul_le_mul_left C ha)

theorem marker_length_control {a n marker C : ℕ}
    (hmarker : 2^n ≤ marker) (hcap : marker ≤ 2^(C*a)) :
    n ≤ C*a := by
  by_contra h
  have hp : (2:ℕ)^(C*a) < 2^n := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

theorem sum_budget (q M : ℕ) (cost : Fin q → ℕ)
    (h : ∀ i, cost i ≤ M) : (∑ i, cost i) ≤ q*M := by
  calc
    _ ≤ ∑ _i : Fin q, M := Finset.sum_le_sum fun i _ => h i
    _ = q*M := by simp

theorem enumerate_budget (n B : ℕ) (cost : Fin (n+1) → ℕ)
    (h : ∀ i, cost i ≤ B) : (∑ i, cost i) ≤ (n+1)*B :=
  sum_budget (n+1) B cost h

theorem controlled_pick {n K : ℕ} (cost : Fin (n+1) → ℕ)
    (h : K ≤ ∑ i, cost i) :
    ∃ i, K ≤ (n+1)*cost i := by
  classical
  by_contra hn
  push_neg at hn
  have hsum : ∑ i : Fin (n+1), (n+1)*cost i < ∑ _i : Fin (n+1), K :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hn i)
  rw [← Finset.mul_sum] at hsum
  simp at hsum
  have hh := Nat.mul_le_mul_left (n+1) h
  omega

#print axioms bad_signed
#print axioms honest_teacher
#print axioms terminal_must_forge
#print axioms smooth_exp
#print axioms linear_query_budget
#print axioms marker_length_control
#print axioms sum_budget
#print axioms enumerate_budget
#print axioms controlled_pick
end Z2747
