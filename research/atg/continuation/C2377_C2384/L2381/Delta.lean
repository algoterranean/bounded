import Std
namespace ATG.L2381

/-- Histories record the actual absolute write (address,symbol). -/
def cell (h : List (Nat × Nat)) (i : Nat) : Nat :=
  match h with
  | [] => 0
  | (j,v)::rest => if j=i then v else cell rest i

theorem cell_cons (h : List (Nat × Nat)) (i j v : Nat) :
    cell ((j,v)::h) i = if j=i then v else cell h i := rfl

theorem cell_no_write (h : List (Nat × Nat)) (i : Nat)
    (hn : ∀ x ∈ h, x.1 ≠ i) : cell h i = 0 := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    have h0 := hn x (by simp)
    have h1 : ∀ y ∈ xs, y.1 ≠ i := by
      intro y hy
      exact hn y (by simp [hy])
    simp [cell, h0, ih h1]

theorem cell_skip (pre post : List (Nat × Nat)) (i v : Nat)
    (hn : ∀ x ∈ pre, x.1 ≠ i) :
    cell (pre ++ (i,v)::post) i = v := by
  induction pre with
  | nil => simp [cell]
  | cons x xs ih =>
    have h0 := hn x (by simp)
    have h1 : ∀ y ∈ xs, y.1 ≠ i := by
      intro y hy
      exact hn y (by simp [hy])
    simp [cell, h0, ih h1]

theorem last_write_unique (h : List (Nat × Nat)) (i v w : Nat)
    (hv : cell h i = v) (hw : cell h i = w) : v=w := by
  exact hv.symm.trans hw

def replay (f : Nat → Nat) (h : List (Nat × Nat)) : Nat → Nat :=
  match h with
  | [] => f
  | (j,v)::rest => fun i => if j=i then v else replay f rest i

theorem cell_replay (h : List (Nat × Nat)) (i : Nat) :
    replay (fun _ => 0) h i = cell h i := by
  induction h with
  | nil => rfl
  | cons x xs ih => simp [replay, cell, ih]

def delta (h : List Bool) : Bool :=
  match h with
  | [] => false
  | b::bs => Bool.xor b (delta bs)

theorem toggle_prefix (h : List Bool) (b : Bool) :
    delta (b::h) = Bool.xor b (delta h) := rfl

#print axioms cell_cons
#print axioms cell_no_write
#print axioms cell_skip
#print axioms last_write_unique
#print axioms cell_replay
#print axioms toggle_prefix
end ATG.L2381
