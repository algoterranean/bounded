import Std
namespace ATG.Menu3236
variable {R X : Type} {m : Nat}

def replay (pick : List R → Fin m) (emit : List R → X → R)
    (a : Fin m → X) : Nat → List R → List R
  | 0, p => p
  | n+1,p => replay pick emit a n (p ++ [emit p (a (pick p))])

def passes (Q : List R → R → Prop) (pick : List R → Fin m)
    (emit : List R → X → R) (a : Fin m → X) : Nat → List R → Prop
  | 0,_ => True
  | n+1,p =>
      Q p (emit p (a (pick p))) ∧
        passes Q pick emit a n (p ++ [emit p (a (pick p))])

theorem append_rounds (pick : List R → Fin m) (emit : List R → X → R)
    (a : Fin m → X) (n : Nat) (p : List R) :
    (replay pick emit a n p).length = p.length + n := by
  induction n generalizing p with
  | zero => simp [replay]
  | succ n ih => simp [replay,ih]; omega

/-- A polynomial menu is replayed in the genuine adaptive order. -/
theorem all_passing (core : Fin m → X → Prop) (Q : List R → R → Prop)
    (pick : List R → Fin m) (emit : List R → X → R) (a : Fin m → X)
    (h : ∀ p x, core (pick p) x → Q p (emit p x))
    (ha : ∀ j, core j (a j)) (n : Nat) (p : List R) :
    passes Q pick emit a n p := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih => exact ⟨h p _ (ha (pick p)), ih _⟩

/-- A winning no-passage proof implies the disjoint conjunction of
    independent menu cores is unsatisfiable, without choosing one hard core. -/
theorem menu_contradiction (core : Fin m → X → Prop) (Q : List R → R → Prop)
    (pick : List R → Fin m) (emit : List R → X → R) (a : Fin m → X)
    (h : ∀ p x, core (pick p) x → Q p (emit p x))
    (n : Nat) (p : List R)
    (win : ¬ passes Q pick emit a n p) :
    ¬ ∀ j, core j (a j) := by
  intro ha
  exact win (all_passing core Q pick emit a h ha n p)

def lit (a : Nat → Bool) (l : Nat × Bool) : Bool := a l.1 == l.2

def mappedLit (π : Nat → Nat) (flip : Nat → Bool) (l : Nat × Bool) :
    Nat × Bool := (π l.1, Bool.xor l.2 (flip l.1))

def mappedAssign (ρ : Nat → Nat) (flip : Nat → Bool) (a : Nat → Bool) :
    Nat → Bool := fun j => Bool.xor (a (ρ j)) (flip (ρ j))

theorem lit_transport (π ρ : Nat → Nat) (flip a : Nat → Bool)
    (h : ∀ i, ρ (π i) = i) (l : Nat × Bool) :
    lit (mappedAssign ρ flip a) (mappedLit π flip l) = lit a l := by
  rcases l with ⟨i,b⟩
  simp only [lit,mappedAssign,mappedLit,h]
  cases a i <;> cases b <;> cases flip i <;> rfl

def clauseVal (a : Nat → Bool) (cl : List (Nat×Bool)) : Bool :=
  cl.any (lit a)

def cnfVal (a : Nat → Bool) (F : List (List (Nat×Bool))) : Bool :=
  F.all (clauseVal a)

theorem clause_transport (π ρ : Nat → Nat) (flip a : Nat → Bool)
    (h : ∀ i, ρ (π i) = i) (cl : List (Nat×Bool)) :
    clauseVal (mappedAssign ρ flip a) (cl.map (mappedLit π flip)) =
      clauseVal a cl := by
  induction cl with
  | nil => rfl
  | cons l ls ih =>
    simp only [clauseVal,List.map_cons,List.any_cons] at ih ⊢
    rw [lit_transport π ρ flip a h,ih]

theorem cnf_transport (π ρ : Nat → Nat) (flip a : Nat → Bool)
    (h : ∀ i, ρ (π i) = i) (F : List (List (Nat×Bool))) :
    cnfVal (mappedAssign ρ flip a) (F.map (List.map (mappedLit π flip))) =
      cnfVal a F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    simp only [cnfVal,List.map_cons,List.all_cons] at ih ⊢
    rw [clause_transport π ρ flip a h,ih]

def Unbounded (S : Nat → Prop) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ S n

theorem not_unbounded_tail (S : Nat → Prop) (h : ¬ Unbounded S) :
    ∃ N, ∀ n, N ≤ n → ¬ S n := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  intro N
  apply Classical.byContradiction
  intro hN
  apply hn
  exact ⟨N, fun n hle hs => hN ⟨n,hle,hs⟩⟩

/-- There is a deepest prefix stage attained on infinitely many scales. -/
theorem maximal_prefix (P : Nat → Nat → Prop) (r : Nat)
    (h0 : Unbounded (P 0)) (hr : ¬ Unbounded (P r)) :
    ∃ j, j < r ∧ Unbounded (P j) ∧ ∃ N, ∀ n, N ≤ n → ¬ P (j+1) n := by
  classical
  induction r with
  | zero => exact False.elim (hr h0)
  | succ r ih =>
    by_cases h : Unbounded (P r)
    · exact ⟨r, Nat.lt_succ_self r,h,not_unbounded_tail _ hr⟩
    · obtain ⟨j,hj,hjU,N,hN⟩ := ih h
      exact ⟨j,Nat.lt_trans hj (Nat.lt_succ_self r),hjU,N,hN⟩

/-- A valid next core witness would extend the maximal passing prefix. -/
theorem exhausted_prefix_bad {B : Type} (P : Nat → Nat → Prop)
    (Range : B → Prop) (j n N : Nat) (b : B)
    (h : ∀ t, N ≤ t → ¬ P (j+1) t)
    (hn : N ≤ n) (hpass : P j n)
    (extend : P j n → Range b → P (j+1) n) :
    ¬ Range b := by
  intro hb
  exact h n hn (extend hpass hb)

#print axioms append_rounds
#print axioms all_passing
#print axioms menu_contradiction
#print axioms lit_transport
#print axioms clause_transport
#print axioms cnf_transport
#print axioms not_unbounded_tail
#print axioms maximal_prefix
#print axioms exhausted_prefix_bad
end ATG.Menu3236
