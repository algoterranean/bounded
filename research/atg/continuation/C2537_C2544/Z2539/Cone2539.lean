import Std
namespace Z2539

/-- Abstract cofinal cap exhaustion. This is a logical kernel, not Łoś. -/
theorem coneComplete {F P : Type} (taut : F → Prop) (flen : F → Nat)
    (plen : P → Nat) (proof : F → P → Prop) (L : Nat → Nat)
    (windows : ∀ j, ∃ k, ∀ f, flen f ≤ L j → taut f →
      ∃ p, proof f p ∧ plen p ≤ L k) :
    ∀ f, (∃ j, flen f ≤ L j) → taut f →
      ∃ p, proof f p ∧ ∃ k, plen p ≤ L k := by
  intro f hf ht
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := windows j
  obtain ⟨p,hp,hl⟩ := hk f hj ht
  exact ⟨p,hp,k,hl⟩

/-- A cone-global upper bound gives the required proof bound for all tail formulas. -/
theorem tailProof {F P : Type} (tail taut : F → Prop) (len : P → Nat)
    (proof : F → P → Prop) (bound : F → Nat) (L : Nat → Nat)
    (complete : ∀ f, taut f → ∃ p, proof f p ∧ ∃ j, len p ≤ L j)
    (subcap : ∀ f, tail f → ∀ j, L j ≤ bound f) :
    ∀ f, tail f → taut f → ∃ p, proof f p ∧ len p ≤ bound f := by
  intro f hf ht
  obtain ⟨p,hp,j,hj⟩ := complete f ht
  exact ⟨p,hp,Nat.le_trans hj (subcap f hf j)⟩

/-- Nonprincipal polynomial cone: every bound has a strictly larger cap
than any fixed polynomial of it. The ordinary naturals lemma expresses the
growth interface used at a nonstandard parameter, not nonstandard induction. -/
theorem nonprincipal {L : Nat → Nat}
    (growth : ∀ j k, ∃ l, (L j)^k < L l)
    (x : Nat) (hx : ∃ j, x≤L j) :
    ∀ k, ∃ l, x^k < L l := by
  intro k
  obtain ⟨j,hj⟩ := hx
  obtain ⟨l,hl⟩ := growth j k
  have hp : x^k ≤ (L j)^k := Nat.pow_le_pow_left hj k
  exact ⟨l,Nat.lt_of_le_of_lt hp hl⟩

/-- Restricted saturation plus totality forces a uniform cap for every
bounded family. The ambient recursive-saturation construction is external. -/
theorem saturatedCap {F : Type} (covered : F → Nat → Prop)
    (mono : ∀ f a b, a≤b → covered f a → covered f b)
    (sat : (∀ n, ∃ f, ∀ j≤n, ¬covered f j) → ∃ f, ∀ n, ¬covered f n)
    (complete : ∀ f, ∃ n, covered f n) :
    ∃ n, ∀ f, covered f n := by
  classical
  by_cases h : ∃ n, ∀ f, covered f n
  · exact h
  · exfalso
    have miss : ∀ n, ∃ f, ∀ j≤n, ¬covered f j := by
      intro n
      by_cases he : ∃ f, ¬covered f n
      · obtain ⟨f,hf⟩ := he
        exact ⟨f,fun j hj hc => hf (mono f j n hj hc)⟩
      · exfalso
        apply h
        refine ⟨n,?_⟩
        intro f
        by_cases hf : covered f n
        · exact hf
        · exact False.elim (he ⟨f,hf⟩)
    obtain ⟨f,hf⟩ := sat miss
    obtain ⟨n,hn⟩ := complete f
    exact hf n hn

/-- Hardness stronger than the whole cone gives a cofinal obstruction. -/
theorem cofinalHard {F P : Type} (taut : F → Prop) (flen : F → Nat)
    (plen : P → Nat) (proof : F → P → Prop) (L : Nat → Nat)
    (hard : ∀ n, ∃ f, n≤flen f ∧ (∃ j, flen f≤L j) ∧ taut f ∧
      ∀ p, (∃ k, plen p≤L k) → ¬proof f p) :
    ∀ n, ∃ f, n≤flen f ∧ taut f ∧
      ∀ p, (∃ k, plen p≤L k) → ¬proof f p := by
  intro n
  obtain ⟨f,hf,_,ht,hp⟩ := hard n
  exact ⟨f,hf,ht,hp⟩

#print axioms coneComplete
#print axioms tailProof
#print axioms nonprincipal
#print axioms saturatedCap
#print axioms cofinalHard
end Z2539
