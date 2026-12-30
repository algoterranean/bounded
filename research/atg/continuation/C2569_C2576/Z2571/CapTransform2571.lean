import Std
namespace Z2571

/-- Abstract compactness interface for the cap theorem. Models, recuts and
bounded absoluteness are justified in the accompanying mathematical proof;
not axiomatized as actual Lean arithmetic/model theory here. -/
theorem uniformCap {Model I W B : Type}
    (prem : Model → I → Prop) (proof : Model → I → W → Prop)
    (within : W → B → Prop)
    (compact : (∀ b, ∃ M i, prem M i ∧ ∀ w, within w b → ¬proof M i w) →
      ∃ M i, prem M i ∧ ∀ b w, within w b → ¬proof M i w)
    (cofinal : ∀ M i, prem M i → ∃ b w, within w b ∧ proof M i w) :
    ∃ b, ∀ M i, prem M i → ∃ w, within w b ∧ proof M i w := by
  classical
  by_cases h : ∃ b, ∀ M i, prem M i → ∃ w, within w b ∧ proof M i w
  · exact h
  · exfalso
    have miss : ∀ b, ∃ M i, prem M i ∧ ∀ w, within w b → ¬proof M i w := by
      intro b
      by_cases hb : ∃ M i, prem M i ∧ ∀ w, within w b → ¬proof M i w
      · exact hb
      · apply False.elim
        apply h
        refine ⟨b,?_⟩
        intro M i hp
        by_cases he : ∃ w, within w b ∧ proof M i w
        · exact he
        · exact False.elim (hb ⟨M,i,hp,fun w hw hpr => he ⟨w,hw,hpr⟩⟩)
    obtain ⟨M,i,hi,hn⟩ := compact miss
    obtain ⟨b,w,hb,hw⟩ := cofinal M i hi
    exact hn b w hb hw

/-- A cap transformer cannot exist at an actual adjacent certified boundary. -/
theorem frontierBlocks {W : Type} (P N : Nat → W → Prop)
    (L : Nat) (len : W → Nat) (f : Nat → W → W)
    (sound : ∀ i u v, P i u → N i v → False)
    (transform : ∀ i p, len p≤L → N (i+1) p → N i (f i p))
    {i : Nat} {u p : W} (hp : P i u) (hn : N (i+1) p) (hc : len p≤L) :
    False := sound i u (f i p) hp (transform i p hc hn)

/-- Standard finite arithmetic kernel of a paid additive proof-length path.
The model proof uses strict bounded prefix PIND only in an S₂ ambient. -/
theorem additiveBound (len : Nat → Nat) (steps B L : Nat)
    (h0 : len 0 + steps*B≤L)
    (stepLaw : ∀ i, i<steps → len (i+1)≤len i+B) :
    ∀ i≤steps, len i≤L := by
  have hs : ∀ i≤steps, len i≤len 0+i*B := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hloc := stepLaw i (by omega)
      rw [Nat.succ_mul]
      omega
  intro i hi
  have hlen := hs i hi
  have hmul := Nat.mul_le_mul_right B hi
  omega

/-- If an actual finite bounded transform path exists, its certified
negative endpoint conflicts with any real positive start witness. -/
theorem terminalConflict {W : Type} (N : Nat → W → Prop)
    (P : Prop) (seq : Nat → W) (steps : Nat)
    (endpoint : N steps (seq 0))
    (stepLaw : ∀ i, i<steps → N (steps-i) (seq i) → N (steps-(i+1)) (seq (i+1)))
    (sound : ∀ w, N 0 w → ¬P) : ¬P := by
  have hs : ∀ i≤steps, N (steps-i) (seq i) := by
    intro i
    induction i with
    | zero => intro _; simpa using endpoint
    | succ i ih =>
      intro hi
      exact stepLaw i (by omega) (ih (by omega))
  have hn := hs steps (Nat.le_refl _)
  rw [Nat.sub_self] at hn
  exact sound (seq steps) hn

#print axioms uniformCap
#print axioms frontierBlocks
#print axioms additiveBound
#print axioms terminalConflict
end Z2571
