import Std
namespace ROOT2095

inductive Reach {V : Type} (edge : V → V → Prop) : V → V → Prop
  | refl (v) : Reach edge v v
  | step {u v w} : edge u v → Reach edge v w → Reach edge u w

theorem reach_trans {V} {edge : V → V → Prop} {u v w}
    (h : Reach edge u v) (j : Reach edge v w) : Reach edge u w := by
  induction h with
  | refl => exact j
  | step e _ ih => exact Reach.step e (ih j)

theorem successorCone {V} {edge : V → V → Prop} {u v : V}
    (h : edge u v) : ∀ w, Reach edge v w → Reach edge u w :=
  fun _ j => Reach.step h j

theorem strictCone {V} {edge : V → V → Prop} {u v : V}
    (h : edge u v) (noReturn : ¬ Reach edge v u) :
    (∀ w, Reach edge v w → Reach edge u w) ∧
    ∃ w, Reach edge u w ∧ ¬ Reach edge v w :=
  ⟨successorCone h, u, Reach.refl u, noReturn⟩

theorem sameCone {V} {edge : V → V → Prop} {u v : V}
    (h : edge u v) (j : Reach edge v u) :
    ∀ w, Reach edge u w ↔ Reach edge v w :=
  fun _ => ⟨reach_trans j, successorCone h _⟩

theorem outsideImageNoReturn {V} {edge : V → V → Prop}
    (I : V → Prop) (lands : ∀ u v, edge u v → I v)
    {u v : V} (h : edge u v) (o : ¬ I u) :
    ¬ Reach edge v u := by
  intro r
  have aux : ∀ {a b}, Reach edge a b → I a → I b := by
    intro a b hr
    induction hr with
    | refl => exact id
    | step he _ ih => exact fun _ => ih (lands _ _ he)
  exact o (aux r (lands _ _ h))


def cardPrefix (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => cardPrefix p n + if p n then 1 else 0

theorem card_mono (p q : Nat → Bool) (n : Nat)
    (h : ∀ j, j<n → p j = true → q j = true) :
    cardPrefix p n ≤ cardPrefix q n := by
  induction n with
  | zero => simp [cardPrefix]
  | succ n ih =>
    have sub := ih (fun j hj => h j (by omega))
    have last := h n (by omega)
    cases hp : p n <;> cases hq : q n <;> simp [cardPrefix, hp, hq] at *
    · exact sub
    · omega
    · exact sub

theorem card_strict (p q : Nat → Bool) (n : Nat)
    (h : ∀ j, j<n → p j = true → q j = true)
    (w : ∃ j, j<n ∧ p j = false ∧ q j = true) :
    cardPrefix p n < cardPrefix q n := by
  induction n with
  | zero => obtain ⟨j,hj,_,_⟩ := w; omega
  | succ n ih =>
    obtain ⟨j,hj,hp,hq⟩ := w
    have hsub : ∀ k, k<n → p k = true → q k = true :=
      fun k hk => h k (by omega)
    by_cases eq : j=n
    · subst j
      have m := card_mono p q n hsub
      simp [cardPrefix,hp,hq]
      omega
    · have m := ih hsub ⟨j, by omega, hp, hq⟩
      have last := h n (by omega)
      cases hpn : p n <;> cases hqn : q n <;> simp [cardPrefix,hpn,hqn] at *
      · exact m
      · omega
      · exact m

def lexDrop (n i m j : Nat) : Prop := m<n ∨ (m=n ∧ j<i)

theorem lexDrop_trans {a b c i j k : Nat}
    (h : lexDrop a i b j) (g : lexDrop b j c k) : lexDrop a i c k := by
  unfold lexDrop at *
  omega

theorem lexDrop_noCycle {a b i j : Nat} (h : lexDrop a i b j)
    (g : lexDrop b j a i) : False := by unfold lexDrop at *; omega

theorem portfolioPass {C : Type} (valid : C → Bool)
    (accepted : C → Prop) (c : C) (ha : accepted c)
    (correct : accepted c → (if valid c then valid c = true else valid c = false)) :
    (if valid c then valid c = true else valid c = false) := correct ha

theorem localMatch (Q1 Q2 Q3 : Prop) (h1 : Q1) (h2 : Q2) (h3 : Q3)
    (win : ¬(Q1 ∧ Q2 ∧ Q3)) : False := win ⟨h1,h2,h3⟩

#print axioms card_mono
#print axioms card_strict
#print axioms reach_trans
#print axioms successorCone
#print axioms strictCone
#print axioms sameCone
#print axioms outsideImageNoReturn
#print axioms lexDrop_trans
#print axioms lexDrop_noCycle
#print axioms portfolioPass
#print axioms localMatch
end ROOT2095
