import Std
namespace ATG.MaxPrefix2914

theorem bounded_max (P : α → Prop) (s : α → Nat) (M : Nat)
    (hb : ∀ x, P x → s x ≤ M) (he : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → s y ≤ s x := by
  classical
  induction M with
  | zero =>
    obtain ⟨x,hx⟩ := he
    exact ⟨x,hx,fun y hy => by have h := hb y hy; omega⟩
  | succ M ih =>
    by_cases h : ∃ x, P x ∧ s x = M+1
    · obtain ⟨x,hx,hs⟩ := h
      exact ⟨x,hx,fun y hy => by rw [hs]; exact hb y hy⟩
    · apply ih
      intro x hx
      have h1 := hb x hx
      have h2 : s x ≠ M+1 := fun hs => h ⟨x,hx,hs⟩
      omega

def score : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,f => score n f+f n

def update {α : Type _} (f : Nat → α) (i : Nat) (x : α) : Nat → α :=
  fun j => if j=i then x else f j

theorem update_score_less (q i : Nat) (f : Nat → Nat) (x : Nat)
    (h : i<q) (hx : f i<x) : score q f < score q (update f i x) := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hi : i=q
    · subst i
      have eqs : score q (update f q x)=score q f := by
        induction q with
        | zero => rfl
        | succ q ih2 =>
          -- Generalize prefix below the updated address via local lemma.
          have aux : ∀ k, k≤q+1 → score k (update f (q+1) x)=score k f := by
            intro k hk
            induction k with
            | zero => rfl
            | succ k ihk =>
              simp only [score]
              rw [ihk (by omega)]
              simp [update,show k≠q+1 by omega]
          exact aux _ (by omega)
      simp [score,update,eqs]
      omega
    · have hq : i<q := by omega
      have hh := ih hq
      simp only [score,update]
      -- fold update in partial score
      change score q f + f q < score q (update f i x) + (if q=i then x else f q)
      rw [if_neg (Ne.symm hi)]
      omega

-- If the chosen maximal array respects local positivity, no slot can
-- be improved by one larger valid prefix, via single-coordinate replacement.
theorem pointwise_of_max (q : Nat) (Valid : Nat → (Nat × β) → Prop)
    (a : Nat → Nat × β)
    (hv : ∀ i, i<q → Valid i (a i))
    (hm : ∀ b : Nat → Nat × β, (∀ i, i<q → Valid i (b i)) →
         score q (fun i => (b i).1) ≤ score q (fun i => (a i).1)) :
    ∀ i x, i<q → Valid i x → x.1 ≤ (a i).1 := by
  intro i x hi hx
  by_cases hh : (a i).1 < x.1
  · let b := update a i x
    have hb : ∀ j, j<q → Valid j (b j) := by
      intro j hj
      by_cases he : j=i
      · subst j; simpa [b,update] using hx
      · simpa [b,update,he] using hv j hj
    have hs := update_score_less q i (fun k => (a k).1) x.1 hi hh
    have e : (fun k => (b k).1) = update (fun k => (a k).1) i x.1 := by
      funext k
      by_cases he : k=i <;> simp [b,update,he]
    have hm' := hm b hb
    rw [e] at hm'
    omega
  · omega

-- A passing signed record has a timely sign, YES a genuine witness,
-- and NO an invalid submitted witness. These are the native Q consequences.
def GoodReply (V : β → Prop) (cap : Option Bool) (w : β) : Prop :=
  (cap = some true ∧ ∃ a, V a) ∨ (cap = some false ∧ ¬ V w)

theorem zero_bad (V : β → Prop) (cap : Option Bool) (dummy : β)
    (hcap : cap=some true) (hn : ¬∃ a, V a) :
    ¬ GoodReply V cap dummy := by
  intro h
  rcases h with h|h
  · exact hn h.2
  · rw [hcap] at h
    cases h.1

theorem one_bad (V0 V1 : β → Prop) (cap : Option Bool) (w : β)
    (hparent : V0 w ∨ V1 w) (hn : ¬∃ a, V1 a)
    (hcap : cap≠some true) :
    ¬ GoodReply V0 cap w := by
  have hw : V0 w := by
    rcases hparent with h|h
    · exact h
    · exact False.elim (hn ⟨w,h⟩)
  intro h
  rcases h with h|h
  · exact hcap h.1
  · exact h.2 hw

#print axioms bounded_max
#print axioms update_score_less
#print axioms pointwise_of_max
#print axioms zero_bad
#print axioms one_bad
end ATG.MaxPrefix2914
