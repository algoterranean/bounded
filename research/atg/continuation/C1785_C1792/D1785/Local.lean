import Std
def run {S : Type} (step : S → S) (s : S) : Nat → S
  | 0 => s
  | n+1 => step (run step s n)
theorem local_trace_unique {S : Type} (step : S → S) (s : S) (trace : Nat → S)
    (h0 : trace 0 = s) (h : ∀ i, trace (i+1) = step (trace i)) :
    ∀ i, trace i = run step s i := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih => simp [run,h,ih]

theorem extension_preserve {V : Type} (old new : V → Bool)
    (used : V → Prop) (fresh : V)
    (hnot : ¬used fresh) (update : ∀ v, v≠fresh → old v=new v) :
    ∀ v, used v → old v=new v := by
  intro v hv
  apply update
  intro hv'
  exact hnot (hv' ▸ hv)

theorem projection_chain {F : Type} (Prov : F → Prop) (And : F → F → F)
    (elim : ∀ a b, Prov (And a b) → Prov a) (a b : F) (h : Prov (And a b)) :
    Prov a := elim a b h

#print axioms local_trace_unique
#print axioms extension_preserve
#print axioms projection_chain
