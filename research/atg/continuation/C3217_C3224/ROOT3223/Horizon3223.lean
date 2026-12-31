import Std
namespace Horizon3223
inductive Tree where
 | leaf (b : Bool)
 | node (l r : Tree)
deriving DecidableEq

def truth : Tree → Bool
 | .leaf b => b
 | .node l r => truth l || truth r

def work : Tree → Nat
 | .leaf _ => 1
 | .node l r => work l + work r + 1

inductive Fault (s : Tree → Option Bool) : Tree → Prop
 | timeout (t) : s t = none → Fault s t
 | leaf (v b) : s (.leaf v) = some b → b ≠ v → Fault s (.leaf v)
 | split (l r b bl br) : s (.node l r) = some b →
     s l = some bl → s r = some br → b ≠ (bl || br) →
     Fault s (.node l r)

def Bad (s : Tree → Option Bool) (t : Tree) : Prop :=
 s t ≠ some (truth t)

theorem fault_has_bad (s : Tree → Option Bool) (t : Tree) (h : Fault s t) :
    ∃ v, work v ≤ work t ∧ Bad s v := by
  cases h with
  | timeout => rename_i hx; exact ⟨t, Nat.le_refl _, by simp [Bad,hx]⟩
  | leaf v b hb hv => exact ⟨.leaf v, Nat.le_refl _, by simp [Bad,truth,hb,hv]⟩
  | split l r b bl br hb hl hr he =>
    by_cases H : Bad s l
    · exact ⟨l, by simp [work]; omega, H⟩
    by_cases G : Bad s r
    · exact ⟨r, by simp [work]; omega, G⟩
    simp [Bad,hl] at H
    simp [Bad,hr] at G
    subst bl; subst br
    exact ⟨.node l r, Nat.le_refl _, by simp [Bad,truth,hb,he]⟩

theorem bad_has_fault (s : Tree → Option Bool) (t : Tree) (h : Bad s t) :
    ∃ v, work v ≤ work t ∧ Fault s v := by
  induction t with
  | leaf v =>
    cases hs : s (.leaf v) with
    | none => exact ⟨.leaf v, Nat.le_refl _, Fault.timeout _ hs⟩
    | some b => exact ⟨.leaf v, Nat.le_refl _, Fault.leaf v b hs (by simpa [Bad,truth,hs] using h)⟩
  | node l r il ir =>
    by_cases H : Bad s l
    · obtain ⟨v,hv,hf⟩ := il H
      exact ⟨v, by simp [work]; omega, hf⟩
    by_cases G : Bad s r
    · obtain ⟨v,hv,hf⟩ := ir G
      exact ⟨v, by simp [work]; omega, hf⟩
    have hl : s l = some (truth l) := by simpa [Bad] using H
    have hr : s r = some (truth r) := by simpa [Bad] using G
    cases hs : s (.node l r) with
    | none => exact ⟨.node l r, Nat.le_refl _, Fault.timeout _ hs⟩
    | some b =>
      have he : b ≠ (truth l || truth r) := by simpa [Bad,truth,hs] using h
      exact ⟨.node l r,Nat.le_refl _,Fault.split l r b (truth l) (truth r) hs hl hr he⟩

theorem horizon_equiv (s : Tree → Option Bool) (N : Nat) :
    (∃ t, work t ≤ N ∧ Fault s t) ↔ (∃ t, work t ≤ N ∧ Bad s t) := by
  constructor
  · rintro ⟨t,ht,hf⟩
    obtain ⟨v,hv,hb⟩ := fault_has_bad s t hf
    exact ⟨v,Nat.le_trans hv ht,hb⟩
  · rintro ⟨t,ht,hb⟩
    obtain ⟨v,hv,hf⟩ := bad_has_fault s t hb
    exact ⟨v,Nat.le_trans hv ht,hf⟩

#print axioms fault_has_bad
#print axioms bad_has_fault
#print axioms horizon_equiv
end Horizon3223
