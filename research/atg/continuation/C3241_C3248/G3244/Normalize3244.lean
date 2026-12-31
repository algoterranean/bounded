import Std
namespace ATG.Normalize3244

/-- Appending a free tail preserves exactly the graph range in the core. -/
theorem free_tail_range {X B Z : Type} (g : X → B) (b : B) (z : Z) :
    (∃ x t, (g x,t)=(b,z)) ↔ (∃ x, g x=b) := by
  constructor
  · rintro ⟨x,t,h⟩
    exact ⟨x,congrArg Prod.fst h⟩
  · rintro ⟨x,h⟩
    exact ⟨x,z,by rw [h]⟩

/-- A packed product range requires all blocks, not just one. -/
theorem parallel_range {I X B : Type} (g : X → B) (b : I → B) :
    (∃ x : I → X, ∀ i, g (x i)=b i) ↔ (∀ i, ∃ x, g x=b i) := by
  constructor
  · rintro ⟨x,h⟩ i
    exact ⟨x i,h i⟩
  · intro h
    exact ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

def U (P : Nat → Prop) : Prop := ∀ N, ∃ n, N ≤ n ∧ P n

theorem tail_of_not_U (P : Nat → Prop) (h : ¬ U P) :
    ∃ N, ∀ n, N ≤ n → ¬ P n := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro N
  apply Classical.byContradiction
  intro hN
  exact hn ⟨N,fun n hle hp => hN ⟨n,hle,hp⟩⟩

/-- For bounded deficiency, choose the smallest recurrent threshold. -/
theorem minimal_def (P : Nat → Nat → Prop) (C : Nat)
    (hc : U (P C)) (h0 : ¬ U (P 0)) :
    ∃ j, 0 < j ∧ j ≤ C ∧ U (P j) ∧ ¬ U (P (j-1)) := by
  classical
  induction C with
  | zero => exact False.elim (h0 hc)
  | succ c ih =>
    by_cases h : U (P c)
    · obtain ⟨j,hj,hjc,hu,hn⟩ := ih h
      exact ⟨j,hj,Nat.le_trans hjc (Nat.le_succ c),hu,hn⟩
    · exact ⟨c+1,Nat.succ_pos _,Nat.le_refl _,hc,by simpa using h⟩

/-- If the next lower deficiency threshold is exhausted, every
    yet-uncertified block is absent whenever its presence would lower it. -/
theorem uncertified_absent {B : Type} (P : Nat → Nat → Prop) (R : B → Prop)
    (j n N : Nat) (b : B) (h : ∀ k, N ≤ k → ¬ P (j-1) k)
    (hn : N ≤ n) (hp : P j n)
    (extend : P j n → R b → P (j-1) n) :
    ¬ R b := by
  intro hb
  exact h n hn (extend hp hb)

section Student
variable {I Y R : Type}
def honestPath (pick : List R → I) (teacher : I → Y)
    (emit : List R → Y → R) (good : I → Y → Prop) :
    Nat → List R → Prop
  | 0,_ => True
  | n+1,p => good (pick p) (teacher (pick p)) ∧
      honestPath pick teacher emit good n (p++[emit p (teacher (pick p))])
def actualPass (pick : List R → I) (teacher : I → Y)
    (emit : List R → Y → R) (Q : List R → R → Prop) :
    Nat → List R → Prop
  | 0,_ => True
  | n+1,p => Q p (emit p (teacher (pick p))) ∧
      actualPass pick teacher emit Q n (p++[emit p (teacher (pick p))])

theorem honest_to_passing (pick : List R → I) (teacher : I → Y)
    (emit : List R → Y → R) (good : I → Y → Prop) (Q : List R → R → Prop)
    (h : ∀ p y, good (pick p) y → Q p (emit p y))
    (n : Nat) (p : List R) :
    honestPath pick teacher emit good n p → actualPass pick teacher emit Q n p := by
  induction n generalizing p with
  | zero => intro _; trivial
  | succ n ih =>
    intro ⟨hnow,hlater⟩
    exact ⟨h p _ hnow,ih _ hlater⟩

theorem winning_forces_mismatch (pick : List R → I) (teacher : I → Y)
    (emit : List R → Y → R) (good : I → Y → Prop) (Q : List R → R → Prop)
    (h : ∀ p y, good (pick p) y → Q p (emit p y))
    (n : Nat) (p : List R)
    (win : ¬ actualPass pick teacher emit Q n p) :
    ¬ honestPath pick teacher emit good n p := by
  intro hgood
  exact win (honest_to_passing pick teacher emit good Q h n p hgood)
end Student

#print axioms free_tail_range
#print axioms parallel_range
#print axioms tail_of_not_U
#print axioms minimal_def
#print axioms uncertified_absent
#print axioms honest_to_passing
#print axioms winning_forces_mismatch
end ATG.Normalize3244
