import Init
namespace R1667

-- Exact standard semantic witness lift used by the fixed double-reflection map.
theorem refutationPullback {A B : Type} (va : A → Prop) (vb : B → Prop)
    (lift : A → B) (hl : ∀ a, va a → vb (lift a))
    (neg : ∀ b, ¬ vb b) : ∀ a, ¬ va a :=
  fun a ha => neg (lift a) (hl a ha)

-- A checked proof-analysis extractor gives a positive witness, provided its
-- published short-proof/checker hypotheses hold.
theorem reflectionPositive {Witness Proof : Type} (valid : Witness → Prop)
    (checkedShort : Proof → Prop) (extract : Proof → Witness)
    (correct : ∀ p, checkedShort p → valid (extract p))
    (p : Proof) (hp : checkedShort p) :
    ∃ w, valid w := ⟨extract p, correct p hp⟩

-- Redundant terminal contradiction can be free while prior successful YES
-- prefix exists only if a separate genuine witness does.
theorem prefixExistence {Witness Record : Type} (valid : Witness → Prop)
    (realRecord : Record → Prop) (r : Record) (hr : realRecord r) :
    (∃ w z, valid w ∧ realRecord z) ↔ ∃ w, valid w := by
  constructor
  · intro h
    obtain ⟨w, _, hw, _⟩ := h
    exact ⟨w, hw⟩
  · intro h
    obtain ⟨w, hw⟩ := h
    exact ⟨w, r, hw, hr⟩

-- This is the semantic core of the SAT decision reduction for symbolic
-- prefix proof recovery. Complexity accounting remains in the paper proof.
theorem checkedSymbolicRecovery {X Cert : Type} (sat : X → Prop)
    (guard : X → Prop) (check : X → Cert → Bool)
    (gen : X → Cert)
    (guardIff : ∀ x, guard x ↔ sat x)
    (sound : ∀ x c, (check x c) = true → guard x)
    (complete : ∀ x, guard x → (check x (gen x)) = true)
    (x : X) :
    sat x ↔ (check x (gen x)) = true := by
  exact ⟨fun h => complete x ((guardIff x).mpr h),
    fun h => (guardIff x).mp (sound x (gen x) h)⟩

end R1667

#print axioms R1667.refutationPullback
#print axioms R1667.reflectionPositive
#print axioms R1667.prefixExistence
#print axioms R1667.checkedSymbolicRecovery
