import Std
namespace A1797

def lookup {Q R : Type} [DecidableEq Q] (defaultVal : R) : List (Q × R) → Q → R
  | [], _ => defaultVal
  | (k,v)::xs,q => if q=k then v else lookup defaultVal xs q

theorem lookup_head {Q R : Type} [DecidableEq Q] (d v : R)
    (k : Q) (xs : List (Q×R)) :
    lookup d ((k,v)::xs) k = v := by simp [lookup]

theorem lookup_distinct {Q R : Type} [DecidableEq Q] (d v₁ v₂ : R)
    (q₁ q₂ : Q) (h : q₁ ≠ q₂) :
    lookup d [(q₁,v₁),(q₂,v₂)] q₂ = v₂ := by
  have hn : q₂ ≠ q₁ := Ne.symm h
  simp [lookup,hn]

theorem selector_dual (covered verified : Bool)
    (h₁ : covered = true → verified = true)
    (h₂ : verified = true → covered = true) :
    covered = false ↔ verified = false := by
  cases covered <;> cases verified <;> simp_all

theorem all_prefix_thresholds {A : Type} (threshold : A → Nat)
    (good : Nat → A → Prop)
    (h : ∀ a j, threshold a ≤ j → good j a)
    (xs : List A) (bound : Nat)
    (hb : ∀ a ∈ xs, threshold a ≤ bound) :
    ∀ a ∈ xs, good bound a := by
  intro a ha
  exact h a bound (hb a ha)

theorem failure_lookup {Q F : Type} (D : Q → Prop) (bad : Q → F → Prop)
    (C : Q → F) (h : ∀ q, D q → bad q (C q)) :
    ¬ ∃ q, D q ∧ ¬ bad q (C q) := by
  intro he
  obtain ⟨q,hq,hn⟩ := he
  exact hn (h q hq)

end A1797
