import Std
namespace ATG.Prefix3018

-- T i b is actual capEval non-timeout on legal key i, otherwise true.
def collected (T : Nat → Nat → Prop) (i : Nat) : Prop :=
  ∃ b, ∀ j ≤ i, T j b

theorem prefix_zero (T : Nat → Nat → Prop) (h : ∃ b, T 0 b) :
    collected T 0 := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ hb⟩

theorem prefix_down (T : Nat → Nat → Prop) (i j : Nat) (h : i≤j)
    (c : collected T j) : collected T i := by
  obtain ⟨b,hb⟩ := c
  exact ⟨b,fun k hk => hb k (Nat.le_trans hk h)⟩

theorem prefix_succ (T : Nat → Nat → Prop) (i : Nat)
    (mono : ∀ j b c, b≤c → T j b → T j c)
    (old : collected T i) (next : ∃ b, T (i+1) b) :
    collected T (i+1) := by
  obtain ⟨b,hb⟩ := old
  obtain ⟨c,hc⟩ := next
  refine ⟨max b c,?_⟩
  intro j hj
  by_cases hji : j≤i
  · exact mono j b _ (Nat.le_max_left _ _) (hb j hji)
  · have eq : j=i+1 := by omega
    subst j
    exact mono _ c _ (Nat.le_max_right _ _) hc

-- Least represented timeout is monotone as the actual cap grows.
def leastFail (T : Nat → Nat → Prop) (b f : Nat) : Prop :=
  ¬T f b ∧ ∀ j<f, T j b

theorem leastFail_mono (T : Nat → Nat → Prop)
    (mono : ∀ j b c, b≤c → T j b → T j c)
    (b c f g : Nat) (hbc : b≤c)
    (hf : leastFail T b f) (hg : leastFail T c g) : f≤g := by
  by_cases h : f≤g
  · exact h
  · have hgf : g<f := by omega
    exact False.elim (hg.1 (mono g b c hbc (hf.2 g hgf)))

theorem leastFail_advance (T : Nat → Nat → Prop)
    (mono : ∀ j b c, b≤c → T j b → T j c)
    (b t f g : Nat) (hf : leastFail T b f)
    (hg : leastFail T t g) (hfDone : T f t) :
    b<t ∧ f<g := by
  have hbt : b<t := by
    by_cases h : b<t
    · exact h
    · exact False.elim (hf.1 (mono f t b (by omega) hfDone))
  have hfg := leastFail_mono T mono b t f g (Nat.le_of_lt hbt) hf hg
  constructor
  · exact hbt
  · by_cases h : f<g
    · exact h
    · have eq : f=g := by omega
      exact False.elim (hg.1 (eq ▸ hfDone))

theorem no_collection_all_caps_fail (T : Nat → Nat → Prop) (B : Nat)
    (h : ¬collected T B) :
    ∀ b, ¬∀ f≤B, T f b :=
  fun b hb => h ⟨b,hb⟩

#print axioms prefix_zero
#print axioms prefix_down
#print axioms prefix_succ
#print axioms leastFail_mono
#print axioms leastFail_advance
#print axioms no_collection_all_caps_fail
end ATG.Prefix3018
