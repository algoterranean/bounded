import Std
namespace ATG.Endpoint3259

/-- Reconstruct endpoints from actual recorded midpoint/reply rows.
Only accepted reply labels matter, no oracle truth on ambient values. -/
def endpoints (l r:Nat) : List (Nat×Bool)→Nat×Nat
  | [] => (l,r)
  | (m,true)::xs => endpoints m r xs
  | (m,false)::xs => endpoints l m xs

theorem left_source (l r:Nat)(xs:List (Nat×Bool)) :
    (endpoints l r xs).1=l∨((endpoints l r xs).1,true)∈xs := by
  induction xs generalizing l r with
  | nil => simp [endpoints]
  | cons p xs ih =>
    obtain ⟨m,b⟩:=p
    cases b with
    | false =>
      rcases ih l m with h|h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    | true =>
      rcases ih m r with h|h
      · right
        change ((endpoints m r xs).1,true)∈(m,true)::xs
        rw [h];exact List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem right_source (l r:Nat)(xs:List (Nat×Bool)) :
    (endpoints l r xs).2=r∨((endpoints l r xs).2,false)∈xs := by
  induction xs generalizing l r with
  | nil => simp [endpoints]
  | cons p xs ih =>
    obtain ⟨m,b⟩:=p
    cases b with
    | false =>
      rcases ih l m with h|h
      · right
        change ((endpoints l m xs).2,false)∈(m,false)::xs
        rw [h];exact List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)
    | true =>
      rcases ih m r with h|h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem actual_boundary (A:Nat→Prop)(l r:Nat)(xs:List (Nat×Bool))
    (hl:A l)(hr:¬A r)
    (ht:∀ m,(m,true)∈xs→A m)
    (hf:∀ m,(m,false)∈xs→¬A m)
    (adj:(endpoints l r xs).2=(endpoints l r xs).1+1) :
    A (endpoints l r xs).1∧¬A ((endpoints l r xs).1+1) := by
  constructor
  · rcases left_source l r xs with h|h
    · rw [h];exact hl
    · exact ht _ h
  · rw [←adj]
    rcases right_source l r xs with h|h
    · rw [h];exact hr
    · exact hf _ h

#print axioms left_source
#print axioms right_source
#print axioms actual_boundary
end ATG.Endpoint3259
