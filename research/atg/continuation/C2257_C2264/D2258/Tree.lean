import Std
namespace D2258

def partHit {L : Type} (c : List L) (inPart truth : L → Prop) : Prop :=
   ∃ x ∈ c, inPart x ∧ truth x

-- Parent actual clause partial truth = OR of child contributions.
theorem split_hit {L : Type} (c : List L) (A B truth : L → Prop) :
    partHit c (fun x => A x ∨ B x) truth ↔
    partHit c A truth ∨ partHit c B truth := by
  constructor
  · rintro ⟨x,hx,hp,ht⟩
    cases hp with
    | inl ha => exact Or.inl ⟨x,hx,ha,ht⟩
    | inr hb => exact Or.inr ⟨x,hx,hb,ht⟩
  · intro h
    rcases h with ⟨x,hx,ha,ht⟩ | ⟨x,hx,hb,ht⟩
    · exact ⟨x,hx,Or.inl ha,ht⟩
    · exact ⟨x,hx,Or.inr hb,ht⟩

-- Exact false crossing flag is a conjunction of falsifying literals,
-- not an unconstrained partial witness.
theorem false_flag {L : Type} (c : List L) (A truth : L → Prop) :
    ¬partHit c A truth ↔ ∀ x∈c, A x → ¬truth x := by
  constructor
  · intro nh x hx ha ht
    exact nh ⟨x,hx,ha,ht⟩
  · intro h
    rintro ⟨x,hx,ha,ht⟩
    exact h x hx ha ht

-- For clauses inside the parent, either a child has already proved
-- internally true, or the two exact crossing contributions suffice.
theorem internal_merge {L : Type} (c : List L) (A B truth : L → Prop)
    (caseSplit : partHit c A truth ∨ partHit c B truth) :
    partHit c (fun x => A x ∨ B x) truth :=
  (split_hit c A B truth).mpr caseSplit

theorem whole_clause {L : Type} (c : List L) (A truth : L → Prop)
    (h : partHit c A truth) : ∃ x∈c,truth x := by
  obtain ⟨x,hx,_,ht⟩ := h
  exact ⟨x,hx,ht⟩

theorem syndrome_merge (a b c : Bool) : (a ^^ b = c) ↔ (a = (c ^^ b)) := by
  cases a <;> cases b <;> cases c <;> decide

-- Child state replacements retain identical future contribution even
-- when the recovered private assignments differ.
theorem merge_equiv (a a' b b' : Bool) (hA:a=a') (hB:b=b') :
    (a||b)=(a'||b') := by rw [hA,hB]

theorem paid_pair_bound (j k j' k' h : Nat)
    (hp:j+k≤h) (hq:j'+k'≤h) :
    (2^j*2^k)*(2^j'*2^k') ≤ 2^(h+h) := by
  calc
    (2^j*2^k)*(2^j'*2^k') = 2^(j+k)*2^(j'+k') := by rw [Nat.pow_add, Nat.pow_add]
    _ ≤ 2^h*2^h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hp) (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hq)
    _ = 2^(h+h) := (Nat.pow_add 2 h h).symm

-- If the global witness's retained leaf state exists at every leaf,
-- and parent transitions are compositional, all ancestors are retained.
inductive T where
 | leaf : Nat → T
 | node : T → T → T
def allLeaves (P : Nat → Prop) : T → Prop
 | .leaf i => P i
 | .node a b => allLeaves P a ∧ allLeaves P b
theorem witness_state_assembled (P : Nat → Prop) (R : T → Prop)
    (leaf : ∀ i,P i→R (.leaf i))
    (merge : ∀ a b,R a→R b→R (.node a b))
    (t : T) (h : allLeaves P t) : R t := by
  induction t with
  | leaf i => exact leaf i h
  | node a b ih1 ih2 => exact merge a b (ih1 h.1) (ih2 h.2)

#print axioms split_hit
#print axioms false_flag
#print axioms internal_merge
#print axioms whole_clause
#print axioms syndrome_merge
#print axioms merge_equiv
#print axioms paid_pair_bound
#print axioms witness_state_assembled
end D2258
