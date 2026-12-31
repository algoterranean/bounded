import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega

namespace Root3311

structure DFA (k : Nat) where
  start : Fin k
  step : Fin k → Fin k
  yes : Fin k → Bool

def walk {k : Nat} (d : DFA k) (q : Fin k) : Nat → Fin k
  | 0 => q
  | n+1 => d.step (walk d q n)

def run {k : Nat} (d : DFA k) (n : Nat) : Fin k := walk d d.start n

theorem walk_add {k : Nat} (d : DFA k) (q : Fin k) (i j : Nat) :
    walk d q (i+j) = walk d (walk d q i) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [walk, ih]

theorem same_future {k : Nat} (d : DFA k) {i j : Nat} (h : run d i = run d j) (s : Nat) :
    run d (i+s) = run d (j+s) := by
  unfold run at h ⊢
  simp only [walk_add, h]

/-- Any literal unary DFA for a nonempty terminal interval must retain
    each of the threshold+1 distinguishable prefix states. -/
theorem threshold_lower {k a : Nat} (d : DFA k)
    (h : ∀ n, d.yes (run d n) = true ↔ a ≤ n) : a+1 ≤ k := by
  let f : Fin (a+1) → Fin k := fun i => run d i
  have hinj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    by_contra hn
    have hbad : ∀ x y : Fin (a+1), x.val < y.val → run d x.val ≠ run d y.val := by
      intro x y hxy hs
      have hy : y.val ≤ a := by omega
      have hfuture := same_future d hs (a-y.val)
      have hyes : d.yes (run d (y.val+(a-y.val))) = true := (h _).2 (by omega)
      rw [← hfuture] at hyes
      have hx := (h _).1 hyes
      omega
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · exact hbad i j hlt he
    · exact hbad j i hgt he.symm
  simpa using Fintype.card_le_of_injective f hinj

def cutoff (a : Nat) : DFA (a+1) where
  start := ⟨0, by omega⟩
  step := fun q => ⟨min (q.val+1) a, by omega⟩
  yes := fun q => decide (a ≤ q.val)

theorem cutoff_run (a n : Nat) : (run (cutoff a) n).val = min n a := by
  induction n with
  | zero => simp [run,walk,cutoff]
  | succ n ih =>
    change min ((run (cutoff a) n).val+1) a = min (n+1) a
    rw [ih]
    omega

theorem cutoff_exact (a n : Nat) :
    (cutoff a).yes (run (cutoff a) n) = true ↔ a ≤ n := by
  change decide (a ≤ (run (cutoff a) n).val) = true ↔ a ≤ n
  rw [cutoff_run]
  simp

def extend {k l : Nat} (d : DFA k) (h : k ≤ l) : DFA l where
  start := ⟨d.start.val, Nat.lt_of_lt_of_le d.start.isLt h⟩
  step := fun q => if hq : q.val < k then
    ⟨(d.step ⟨q.val,hq⟩).val, Nat.lt_of_lt_of_le (d.step ⟨q.val,hq⟩).isLt h⟩
    else q
  yes := fun q => if hq : q.val < k then d.yes ⟨q.val,hq⟩ else false

theorem extend_run {k l : Nat} (d : DFA k) (h : k ≤ l) (n : Nat) :
    run (extend d h) n = ⟨(run d n).val, Nat.lt_of_lt_of_le (run d n).isLt h⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (extend d h).step (run (extend d h) n) =
      ⟨(d.step (run d n)).val, Nat.lt_of_lt_of_le (d.step (run d n)).isLt h⟩
    rw [ih]
    simp [extend, (run d n).isLt]

theorem extend_accept {k l : Nat} (d : DFA k) (h : k ≤ l) (n : Nat) :
    (extend d h).yes (run (extend d h) n) = d.yes (run d n) := by
  rw [extend_run]
  simp [extend, (run d n).isLt]

def blank (k : Nat) (hk : 0 < k) : DFA k where
  start := ⟨0,hk⟩
  step := id
  yes := fun _ => false

def Correct {k : Nat} (d : DFA k) (B : Nat → Prop) : Prop :=
  ∀ n, d.yes (run d n) = true ↔ B n

/-- The first positive length, not the code of a proof, determines the
    exact automaton size. This checks purely finite resource semantics. -/
theorem first_positive_threshold (B : Nat → Prop) [DecidablePred B]
    (mono : ∀ i j, i ≤ j → B i → B j) (h : ∃ n, B n) :
    ∀ n, B n ↔ Nat.find h ≤ n := by
  classical
  intro n
  exact ⟨fun hn => Nat.find_min' h hn, fun hn => mono _ _ hn (Nat.find_spec h)⟩

theorem exact_budget (B : Nat → Prop)
    (mono : ∀ i j, i ≤ j → B i → B j) (k : Nat) :
    (∃ d : DFA k, Correct d B) ↔
      0 < k ∧ ((∀ n, ¬ B n) ∨ B (k-1)) := by
  classical
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨Nat.zero_lt_of_lt d.start.isLt,?_⟩
    by_cases h : ∃ n, B n
    · right
      have ht := first_positive_threshold B mono h
      have lb := threshold_lower d (fun n => (hd n).trans (ht n))
      exact (ht _).2 (by omega)
    · left
      exact fun n hn => h ⟨n,hn⟩
  · rintro ⟨hk,hnone|hhit⟩
    · refine ⟨blank k hk,?_⟩
      intro n
      simp [blank, hnone n]
    · have h : ∃ n, B n := ⟨_,hhit⟩
      have ht := first_positive_threshold B mono h
      have leq : Nat.find h + 1 ≤ k := by
        have hle := (ht _).1 hhit
        omega
      refine ⟨extend (cutoff (Nat.find h)) leq,?_⟩
      intro n
      rw [extend_accept,cutoff_exact]
      exact (ht n).symm

theorem some_automaton (B : Nat → Prop)
    (mono : ∀ i j, i ≤ j → B i → B j) :
    ∃ k, ∃ d : DFA k, Correct d B := by
  classical
  by_cases h : ∃ n, B n
  · obtain ⟨n,hn⟩ := h
    exact ⟨n+1, (exact_budget B mono (n+1)).2 ⟨by omega, Or.inr (by simpa using hn)⟩⟩
  · exact ⟨1, (exact_budget B mono 1).2 ⟨by decide, Or.inl (fun n hn => h ⟨n,hn⟩)⟩⟩

/-- At any fixed checked prefix, an existential state budget is exactly
    the absence of every future positive length. -/
theorem checked_budget (B : Nat → Prop)
    (mono : ∀ i j, i ≤ j → B i → B j) {k : Nat} (hk : 0 < k)
    (safe : ¬ B (k-1)) :
    (∃ d : DFA k, Correct d B) ↔ (∀ n, ¬ B n) := by
  rw [exact_budget B mono k]
  simp [hk,safe]

#print axioms threshold_lower
#print axioms cutoff_run
#print axioms cutoff_exact
#print axioms extend_accept
#print axioms exact_budget
#print axioms some_automaton
#print axioms checked_budget

end Root3311
