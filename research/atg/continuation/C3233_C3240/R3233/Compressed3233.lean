import Std
namespace ATG.Compressed3233

/-- A concise descriptor has exactly one output word. The abstract
membership predicate stands for the fixed NE machine in the external theorem. -/
structure Output (α : Type) where
  word : List α
  legal : Prop
  negative : Prop

def LengthClaim (o : Output α) (l : Nat) : Prop :=
  o.legal ∧ o.negative ∧ o.word.length = l

def BitClaim (o : Output α) (i : Nat) (b : α) : Prop :=
  o.legal ∧ o.negative ∧ o.word[i]? = some b

theorem packed_sound (o : Output α) (F : List α)
    (hl : LengthClaim o F.length)
    (hb : ∀ i : Fin F.length, BitClaim o i.val F[i.val]) :
    o.legal ∧ o.negative ∧ o.word = F := by
  refine ⟨hl.1, hl.2.1, ?_⟩
  apply List.ext_getElem?
  intro i
  by_cases h : i < F.length
  · rw [List.getElem?_eq_getElem h]; exact (hb ⟨i,h⟩).2.2
  · have h' : ¬ i < o.word.length := by simpa [hl.2.2] using h
    simp [h, h']

theorem exact_claims (o : Output α) (h₀ : o.legal) (h₁ : o.negative) :
    LengthClaim o o.word.length ∧
      ∀ i : Fin o.word.length, BitClaim o i.val o.word[i.val] := by
  refine ⟨⟨h₀,h₁,rfl⟩, ?_⟩
  intro i
  exact ⟨h₀,h₁,by simp⟩

/-- Physical packed cost across one length and all bit transcripts. -/
theorem packed_cost (l b : Nat) (size : Fin (l+1) → Nat)
    (h : ∀ i, size i ≤ b) :
    (List.ofFn size).sum ≤ (l+1)*b := by
  have le_sum : ∀ xs : List Nat, (∀ x ∈ xs, x ≤ b) → xs.sum ≤ xs.length*b := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro hall
      have hx := hall x (by simp)
      have hxs := ih (fun y hy => hall y (by simp [hy]))
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  simpa using le_sum (List.ofFn size) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact h i)

#print axioms packed_sound
#print axioms exact_claims
#print axioms packed_cost
end ATG.Compressed3233
