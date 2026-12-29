import Std
namespace Z1726

/-- Exact descriptor-index diagonal, no recursion theorem. -/
theorem descriptor_liar {D A F C : Type} (G : A → F)
    (SAT : F → Prop) (Accept : D → A → C → Prop)
    (code : D) (selfarg : A)
    (compile : SAT (G selfarg) ↔ ∃ c, Accept code selfarg c)
    (classify : (¬SAT (G selfarg)) ↔ ∃ c, Accept code selfarg c) : False := by
  have no : ¬SAT (G selfarg) := fun h => (classify.mpr (compile.mp h)) h
  exact no (compile.mpr (classify.mp no))

/-- Padding need not hit every length exactly; fixed step is enough. -/
theorem padded_window (n f t k : Nat) (ht : 0 < t)
    (small : f < n) (lower : n ≤ f+k*t)
    (prev : k > 0 → f+(k-1)*t < n) :
    n ≤ f+k*t ∧ f+k*t < n+t := by
  refine ⟨lower,?_⟩
  have hk : k > 0 := by
    by_cases h : k=0
    · subst k; simp at lower; omega
    · omega
  have hp := prev hk
  have eq : k*t = (k-1)*t+t := by
    have h : k = k-1+1 := by omega
    calc
      k*t = (k-1+1)*t := congrArg (fun x : Nat => x*t) h
      _ = (k-1)*t+t := by rw [Nat.add_mul,Nat.one_mul]
  rw [eq]
  omega

/-- A full-cut negative key is ambient negative if all actual positives have a represented witness. -/
theorem full_cut_negative {F W : Type} (Sat : F → W → Prop)
    (retained : W → Prop) (f : F)
    (closure : ∀ w, Sat f w → retained w)
    (internalNeg : ¬ ∃ w, retained w ∧ Sat f w) : ¬∃ w, Sat f w := by
  intro h
  obtain ⟨w,hw⟩ := h
  exact internalNeg ⟨w,closure w hw,hw⟩

theorem bounded_accept_exact {F W C : Type} (Sat : F → W → Prop)
    (Accept : F → C → Prop) (f : F)
    (safe : ∀ c w, Accept f c → Sat f w → False)
    (complete : (¬∃ w, Sat f w) → ∃ c, Accept f c) :
    (¬∃ w, Sat f w) ↔ ∃ c, Accept f c := by
  constructor
  · exact complete
  · intro hc hs
    obtain ⟨c,hc⟩ := hc
    obtain ⟨w,hw⟩ := hs
    exact safe c w hc hw

#print axioms descriptor_liar
#print axioms padded_window
#print axioms full_cut_negative
#print axioms bounded_accept_exact
end Z1726
