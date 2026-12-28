import Std
namespace Cycle1142

/-- A semantic law of a SAT-search circuit on a fixed box of parameters. -/
theorem local_search_elimination {X Y : Type}
    (box : X → Prop) (rel : X → Y → Prop) (pick : X → Y)
    (complete : ∀ x, box x → ∀ y, rel x y → rel x (pick x)) :
    ∀ x, box x → ((∃ y, rel x y) ↔ rel x (pick x)) := by
  intro x hx
  constructor
  · rintro ⟨y, hy⟩
    exact complete x hx y hy
  · intro h
    exact ⟨pick x,h⟩

/-- The same search eliminates a bounded universal by seeking a counterexample. -/
theorem local_counterexample_elimination {X Y : Type}
    (box : X → Prop) (guard rel : X → Y → Prop) (pick : X → Y)
    (complete : ∀ x, box x → ∀ y, (guard x y ∧ ¬ rel x y) →
        (guard x (pick x) ∧ ¬ rel x (pick x))) :
    ∀ x, box x → ((∀ y, guard x y → rel x y) ↔
       ¬ (guard x (pick x) ∧ ¬ rel x (pick x))) := by
  classical
  intro x hx
  constructor
  · intro h hn
    exact hn.2 (h (pick x) hn.1)
  · intro h y hg
    by_cases hr : rel x y
    · exact hr
    · exact False.elim (h (complete x hx y ⟨hg,hr⟩))

inductive BFormula (D : Type) where
  | atom : (List D → Bool) → BFormula D
  | neg : BFormula D → BFormula D
  | conj : BFormula D → BFormula D → BFormula D
  | existsQ : (List D → D → Bool) → BFormula D → BFormula D
  | forallQ : (List D → D → Bool) → BFormula D → BFormula D

def Sem {D : Type} : BFormula D → List D → Prop
  | .atom r, e => r e = true
  | .neg f, e => ¬ Sem f e
  | .conj f g, e => Sem f e ∧ Sem g e
  | .existsQ b f, e => ∃ x, b e x = true ∧ Sem f (x :: e)
  | .forallQ b f, e => ∀ x, b e x = true → Sem f (x :: e)

def LocalEval {D : Type} (ask : (D → Bool) → Bool) : BFormula D → List D → Bool
  | .atom r, e => r e
  | .neg f, e => ! LocalEval ask f e
  | .conj f g, e => LocalEval ask f e && LocalEval ask g e
  | .existsQ b f, e => ask (fun x => b e x && LocalEval ask f (x :: e))
  | .forallQ b f, e => ! ask (fun x => b e x && ! LocalEval ask f (x :: e))

/-- Syntax induction for nested finite-box elimination. This is an abstract
    oracle semantic lemma; it is not a formalization of the object PV calculus. -/
theorem localEval_correct {D : Type} (ask : (D → Bool) → Bool)
    (spec : ∀ r, ask r = true ↔ ∃ x, r x = true)
    (f : BFormula D) (e : List D) :
    LocalEval ask f e = true ↔ Sem f e := by
  classical
  induction f generalizing e with
  | atom r => rfl
  | neg f ih =>
    simp [LocalEval, Sem, ← ih]
  | conj f g ihf ihg =>
    simp [LocalEval, Sem, ihf, ihg]
  | existsQ b f ih =>
    simp [LocalEval, Sem, spec, ih]
  | forallQ b f ih =>
    rw [LocalEval, Sem]
    have h : ask (fun x => b e x && ! LocalEval ask f (x :: e)) = true ↔
        ∃ x, b e x = true ∧ ¬ Sem f (x :: e) := by
      simp [spec, ← ih]
    constructor
    · intro hn x hx
      by_cases H : Sem f (x :: e)
      · exact H
      · have hA := h.mpr ⟨x, hx, H⟩
        simp [hA] at hn
    · intro H
      have hn : ¬ ask (fun x => b e x && ! LocalEval ask f (x :: e)) = true := by
        intro hh
        obtain ⟨x,hx,hs⟩ := h.mp hh
        exact hs (H x hx)
      cases hh : ask (fun x => b e x && ! LocalEval ask f (x :: e))
      · rfl
      · exact False.elim (hn hh)

/-- Bounded equivalence, not global uniform equivalence, suffices for
    transferring a bounded induction instance. -/
theorem bounded_induction_transfer (A B : Nat → Prop) (n : Nat)
    (equiv : ∀ i, i ≤ n → (A i ↔ B i))
    (base : A 0)
    (step : ∀ i, i < n → A i → A (i+1)) :
    A n := by
  have hB : ∀ k, k ≤ n → B k := by
    intro k
    induction k with
    | zero => intro _; exact (equiv 0 (Nat.zero_le n)).mp base
    | succ k ih =>
      intro hk
      have hlt : k < n := Nat.lt_of_succ_le hk
      have hAk := (equiv k (Nat.le_of_lt hlt)).mpr (ih (Nat.le_of_lt hlt))
      exact (equiv (k+1) hk).mp (step k hlt hAk)
  exact (equiv n (Nat.le_refl n)).mpr (hB n (Nat.le_refl n))

/-- The model chain only needs truth in the prefix and falsity in the next
    stage. Given soundness, internal proof-freeness follows retroactively. -/
theorem proof_free_before_falsifier {W : Type}
    (isProof : Prop) (truth : W → Prop)
    (sound : isProof → ∀ w, truth w) (falsifier : W)
    (hf : ¬ truth falsifier) : ¬ isProof := by
  intro hp
  exact hf (sound hp falsifier)

/-- A proof simulation cascade, stated without confusing standard truth
    with proof-theoretic provability. -/
theorem collapse_obstruction (D Tcollapse PsimQ : Prop)
    (collapse : D → Tcollapse) (sim : Tcollapse → PsimQ)
    (gap : ¬ PsimQ) : ¬ D := by
  intro d
  exact gap (sim (collapse d))

end Cycle1142
