import Std
namespace Z2587

/-- In a completed extension, a retained refutation of the short proof
query forces the positive/falsifier branch. -/
theorem forcedPositive {E : Type} (pos short refuted : E → Prop)
    (tail : ∀ e, pos e ∨ short e)
    (sound : ∀ e, refuted e → ¬short e)
    (e : E) (hr : refuted e) : pos e := by
  rcases tail e with hp | hs
  · exact hp
  · exact False.elim (sound e hr hs)

theorem negativeExtensionIff {E : Type} (eligible : E → Prop)
    (pos short : E → Prop) (refuted : Prop)
    (total : ∀ e, eligible e → pos e ∨ short e)
    (persist : refuted → ∀ e, eligible e → ¬short e)
    (repair : ¬refuted → ∃ e, eligible e ∧ short e)
    (sound : ∀ e, short e → ¬pos e) :
    (∃ e, eligible e ∧ ¬pos e) ↔ ¬refuted := by
  constructor
  · intro h hr
    obtain ⟨e,he,hn⟩ := h
    rcases total e he with hp | hs
    · exact hn hp
    · exact persist hr e he hs
  · intro hr
    obtain ⟨e,he,hs⟩ := repair hr
    exact ⟨e,he,sound e hs⟩

/-- Higher-closed boundary obstruction: if lack of a short-proof
refutation permits a certified opposite-sign pair, it cannot occur. -/
theorem boundaryRefuted {E : Type} (paired : E → Prop)
    (refuted : Prop) (forbidden : ∀ e, ¬paired e)
    (repair : ¬refuted → ∃ e, paired e) : refuted := by
  classical
  by_cases h : refuted
  · exact h
  · obtain ⟨e,he⟩ := repair h
    exact False.elim (forbidden e he)

/-- Given noPair persistence, a genuine short-proof refutation forbids any
actual proof, not just a short proof, in every cofinal eligible extension. -/
theorem refutedNoProof {E : Type} (eligible proof refut : E → Prop)
    (noPair : ∀ e, eligible e → ¬(proof e ∧ refut e))
    (persist : ∀ e, eligible e → refut e) :
    ∀ e, eligible e → ¬proof e := by
  intro e he hp
  exact noPair e he ⟨hp,persist e he⟩

/-- A fixed-cap extension theorem now supplies actual proof-of-absence
certificates for all old caps. Only the logical implication is checked here. -/
theorem allCapRefutations {C E : Type} (refut : C → Prop)
    (eligible : E → Prop) (proof : C → E → Prop)
    (noProof : ∀ c e, eligible e → ¬proof c e)
    (repair : ∀ c, ¬refut c → ∃ e, eligible e ∧ proof c e) :
    ∀ c, refut c := by
  classical
  intro c
  by_cases h : refut c
  · exact h
  · obtain ⟨e,he,hp⟩ := repair c h
    exact False.elim (noProof c e he hp)

/-- Pure rate cut closure interface: a local proof window up to each
cofinal Q iterate pays all short proofs. -/
theorem qWindowTail {F P : Type} (Q C : Nat → Nat)
    (flen : F → Nat) (plen : P → Nat) (proof : F → P → Prop) (taut : F → Prop)
    (windows : ∀ k f, flen f≤C k → taut f →
                    ∃ p, proof f p ∧ plen p≤Q (flen f))
    (Qclosed : ∀ k n, n≤C k → ∃ l, Q n≤C l) :
    ∀ f, (∃ k,flen f≤C k) → taut f →
            ∃ p, proof f p ∧ plen p≤Q (flen f) ∧ ∃ l,plen p≤C l := by
  intro f hf ht
  obtain ⟨k,hk⟩ := hf
  obtain ⟨p,hp,hs⟩ := windows k f hk ht
  obtain ⟨l,hl⟩ := Qclosed k (flen f) hk
  exact ⟨p,hp,hs,l,Nat.le_trans hs hl⟩

#print axioms forcedPositive
#print axioms negativeExtensionIff
#print axioms boundaryRefuted
#print axioms refutedNoProof
#print axioms allCapRefutations
#print axioms qWindowTail
end Z2587
