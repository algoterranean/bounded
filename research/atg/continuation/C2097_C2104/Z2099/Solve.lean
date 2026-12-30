import Std
namespace Z2099

theorem resolve_lift (p n : Bool) :
    (∃ x : Bool, (p || x)=true ∧ (n || !x)=true) ↔ (p || n)=true := by
  cases p <;> cases n
  · simp
  · exact ⟨fun _ => rfl, fun _ => ⟨true,rfl,rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨false,rfl,rfl⟩⟩
  · exact ⟨fun _ => rfl, fun _ => ⟨false,rfl,rfl⟩⟩

theorem dp_sound_compl {I J : Type} (P : I → Prop) (N : J → Prop)
    (h : ∀ i j, P i ∨ N j) :
    (∀ i,P i) ∨ (∀ j,N j) := by
  classical
  by_cases hp : ∀ i,P i
  · exact Or.inl hp
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp hp
    exact Or.inr (fun j => (h i j).resolve_left hi)

theorem dp_pair_necessity {I J : Type} (P : I → Prop) (N : J → Prop)
    (h : (∀ i,P i) ∨ (∀ j,N j)) : ∀ i j, P i ∨ N j := by
  intro i j
  exact h.elim (fun h => Or.inl (h i)) (fun h => Or.inr (h j))

inductive Path {V : Type} (edge : V → V → Prop) : V → V → Prop
 | refl (u : V) : Path edge u u
 | step {u v w : V} : edge u v → Path edge v w → Path edge u w

theorem path_truth {V} {edge : V → V → Prop} (A : V → Prop)
    (h : ∀ u v, edge u v → A u → A v) {u v : V} (p : Path edge u v) :
      A u → A v := by
  induction p with
  | refl => exact id
  | step e _ ih => exact fun hu => ih (h _ _ e hu)

theorem component_equiv {V} {edge : V → V → Prop} (A : V → Prop)
    (h : ∀ u v, edge u v → A u → A v) {u v : V}
    (p : Path edge u v) (q : Path edge v u) : A u ↔ A v :=
  ⟨path_truth A h p,path_truth A h q⟩

theorem component_contradiction {V} {edge : V → V → Prop} (A : V → Prop)
    (h : ∀ u v, edge u v → A u → A v) {u v : V}
    (p : Path edge u v) (q : Path edge v u)
    (neg : A v ↔ ¬ A u) : False := by
  have eq := component_equiv A h p q
  have hn : ¬ A u := fun ha => neg.mp (eq.mp ha) ha
  exact hn (eq.mpr (neg.mpr hn))

theorem independent_component_cover {I : Type} {X : I → Type}
    (C : (i : I) → X i → Prop)
    (w : (i : I) → X i) (hw : ∀ i, C i (w i)) :
    ∃ q : (i : I) → X i, ∀ i, C i (q i) := ⟨w,hw⟩

theorem dead_component {I : Type} {X : I → Type} (C : (i : I) → X i → Prop)
    (i : I) (bad : ¬∃ w, C i w) :
    ¬∃ q : (j : I) → X j, ∀ j,C j (q j) :=
  fun ⟨q,h⟩ => bad ⟨q i,h i⟩

theorem solved_first_masks (E T err₂ err₃ : Nat)
    (h₂ : E ≤ 2*T+6*err₂) (h₃ : T≤4*err₃) : E≤6*err₂+8*err₃ := by omega
#print axioms resolve_lift
#print axioms dp_sound_compl
#print axioms dp_pair_necessity
#print axioms path_truth
#print axioms component_equiv
#print axioms component_contradiction
#print axioms independent_component_cover
#print axioms dead_component
#print axioms solved_first_masks
end Z2099
