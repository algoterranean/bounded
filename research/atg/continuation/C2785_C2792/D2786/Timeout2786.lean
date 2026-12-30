import PaperITerminalFormula
namespace D2786
open PaperI.Native PaperI.TerminalFormula

/-- If an actual decision has a real accepting first history, every
candidate shorter first terminal history is necessarily that same
accepting history. This uses no ambient soundness of E. -/
theorem no_early_no {E raw : Bits} {C : Code} {a b : Nat}
    {xs ys : List Config} (he : parseMarked .decision E = some C)
    (hx : firstTerminalRows .decision C raw a xs)
    (hy : firstTerminalRows .decision C raw b ys)
    (hyes : (ys.getD b (initial .decision (some C) b)).state = C.q)
    (hno : (xs.getD a (initial .decision (some C) a)).state = C.q+1) :
    False := by
  obtain ⟨_,hs⟩ := genuine_first_unique he hx hy
  omega

/-- A checked bounded inversion simulation missing an eventual genuine YES
    implies a later first accepting terminal; rejecting early cannot occur. -/
theorem planted_escape {E raw : Bits} {C : Code} {t T : Nat}
    {ys : List Config} (he : parseMarked .decision E = some C)
    (hy : firstTerminalRows .decision C raw t ys)
    (hyes : (ys.getD t (initial .decision (some C) t)).state = C.q)
    (hmiss : ∀ (a : Nat) (xs : List Config), a ≤ T →
      firstTerminalRows .decision C raw a xs →
      (xs.getD a (initial .decision (some C) a)).state ≠ C.q) :
    T<t := by
  by_contra! ht
  exact hmiss t ys ht hy hyes

theorem no_wrong_sign {E raw : Bits} {C : Code} {a b : Nat}
    {xs ys : List Config} (he : parseMarked .decision E = some C)
    (hx : firstTerminalRows .decision C raw a xs)
    (hy : firstTerminalRows .decision C raw b ys)
    (v v' : Bool)
    (ha : (xs.getD a (initial .decision (some C) a)).state = if v then C.q else C.q+1)
    (hb : (ys.getD b (initial .decision (some C) b)).state = if v' then C.q else C.q+1) :
    a=b ∧ v=v' := by
  obtain ⟨ht,hs⟩ := genuine_first_unique he hx hy
  refine ⟨ht,?_⟩
  rw [ha,hb] at hs
  cases v <;> cases v' <;> simp_all

#print axioms no_wrong_sign
#print axioms no_early_no
#print axioms planted_escape
end D2786
