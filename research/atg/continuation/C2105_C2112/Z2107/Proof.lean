import Std
namespace Z2107
theorem resolve_sound (A B X : Prop) (h1 : A ∨ X) (h2 : B ∨ ¬X) : A ∨ B := by
  rcases h1 with ha|hx
  · exact Or.inl ha
  · exact h2.elim Or.inr (fun hn=>False.elim (hn hx))

theorem imply_compose (A B C : Prop) (h1 : A→B) (h2 : B→C) : A→C :=
  fun a => h2 (h1 a)

theorem imply_clause (A B C : Prop) (h : A→B) (p : A∨C) : B∨C :=
  p.elim (fun a=>Or.inl (h a)) Or.inr

theorem opposite_paths (X : Prop) (h1 : X→¬X) (h2 : ¬X→X) : False := by
  have hn : ¬X := fun x=>h1 x x
  exact hn (h2 hn)

theorem dead_child_complete {A B : Type} (reachA : A→Prop) (reachB : B→Prop)
    (pairs : List (A×B)) (h : ∀ p∈pairs, ¬reachA p.1 ∨ ¬reachB p.2) :
    ¬∃ p∈pairs, reachA p.1 ∧ reachB p.2 := by
  intro ⟨p,hp,ha,hb⟩
  exact (h p hp).elim (fun x=>x ha) (fun x=>x hb)

-- Full forbidden assignment blockers weaken and resolve one coordinate.
theorem fixed_prefix_resolve (Prefix X : Prop)
    (left : ¬(Prefix ∧ X)) (right : ¬(Prefix ∧ ¬X)) : ¬Prefix := by
  intro hp
  by_cases hx : X
  · exact left ⟨hp,hx⟩
  · exact right ⟨hp,hx⟩

theorem finite_extension_exclusion {A B : Type}
    (matchA : A → Prop) (extend : A → B → Prop)
    (complete : ∀ a,matchA a → ∃ b,extend a b)
    (dead : ∀ a b,extend a b → ¬matchA a) :
    ¬∃ a,matchA a := by
  intro ⟨a,ha⟩
  obtain ⟨b,hb⟩:=complete a ha
  exact dead a b hb ha

theorem splice_sound {F E K : Type}
    (old : F→Prop) (defs : E→Prop) (target : K→Prop)
    (lift : ∀ f,old f → ∃ e,defs e)
    (forward : ∀ f e,old f → defs e → ∃ k,target k)
    (negative : ¬∃ k,target k) :
    ¬∃ f,old f := by
  intro ⟨f,hf⟩
  obtain ⟨e,he⟩:=lift f hf
  exact negative (forward f e hf he)

theorem tree_partition_glue {V : Type} (x y : V→Bool)
    (L R : V→Prop) (same : ∀ v,L v→R v→x v=y v) :
    ∃ z : V→Bool,(∀ v,L v→z v=x v) ∧ (∀ v,R v→z v=y v) := by
  classical
  let z := fun v=>if L v then x v else y v
  refine ⟨z,?_,?_⟩
  · intro v hl; simp [z,hl]
  · intro v hr
    by_cases hl:L v
    · simp [z,hl,same v hl hr]
    · simp [z,hl]
#print axioms resolve_sound
#print axioms imply_compose
#print axioms imply_clause
#print axioms opposite_paths
#print axioms dead_child_complete
#print axioms fixed_prefix_resolve
#print axioms finite_extension_exclusion
#print axioms splice_sound
#print axioms tree_partition_glue
end Z2107
