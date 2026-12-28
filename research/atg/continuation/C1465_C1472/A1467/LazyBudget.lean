import Std

theorem budgetStep (used p l S : Nat)
    (h : used ≤ 2+p+l) (hS : 2+(p+1)+l ≤ S) :
    used+1 ≤ S := by omega

theorem preserveRead (e e' : Nat → Nat) (P : Nat → Prop)
    (h : ∀ i, P i → e i = e' i) (i : Nat) (hi : P i) :
    e i = e' i := h i hi

theorem preservePath (δ δ' : Nat → Bool → Nat) (s : Nat) (bs : List Bool)
    (h : ∀ (u : Nat) (b : Bool), δ u b = δ' u b) :
    bs.foldl δ s = bs.foldl δ' s := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [h s b]
    exact ih _
#print axioms budgetStep
#print axioms preservePath

def PathAgree (δ δ' : Nat → Bool → Nat) (s : Nat) : List Bool → Prop
  | [] => True
  | b::bs => δ s b = δ' s b ∧ PathAgree δ δ' (δ s b) bs

theorem preserveFrozenPath (δ δ' : Nat → Bool → Nat) (s : Nat) (bs : List Bool)
    (h : PathAgree δ δ' s bs) :
    bs.foldl δ s = bs.foldl δ' s := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [PathAgree] at h
    simp only [List.foldl_cons]
    rw [← h.1]
    exact ih _ h.2

#print axioms preserveFrozenPath
