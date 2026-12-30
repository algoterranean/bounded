import Std
namespace RootStructural2575

-- Finite arithmetic interface of the actual first-terminal proof.
theorem forced_endpoint_nat (Sat : Nat → Prop) (termK termM : Nat → Bool → Prop)
    (T : Nat) (up : ∀ h b, termK h b → termM h b)
    (unique : ∀ h b b', termM h b → termM h b' → b=b')
    (base : Sat 0) (successor : ∀ h, h<T → Sat h → Sat (h+1))
    (total : ∀ h, h≤T → (termK h true ∧ Sat h) ∨ (termK h false ∧ ¬Sat h)) :
    Sat T := by
  have yes : ∀ h, h≤T → (termM h true ↔ Sat h) := by
    intro h ht
    rcases total h ht with hyes|hno
    · exact ⟨fun _=>hyes.2,fun _=>up _ _ hyes.1⟩
    · exact ⟨fun hy=>False.elim (Bool.false_ne_true (unique _ _ _ (up _ _ hno.1) hy)),
             fun hy=>False.elim (hno.2 hy)⟩
  have hh : ∀ h, h≤T → termM h true := by
    intro h
    induction h with
    | zero => intro _; exact (yes 0 (Nat.zero_le _)).mpr base
    | succ h ih =>
      intro ht
      exact (yes (h+1) ht).mpr (successor h (by omega)
        ((yes h (by omega)).mp (ih (by omega))))
  exact (yes T (Nat.le_refl _)).mp (hh T (Nat.le_refl _))

/-- Candidate witness selection: testing all polynomially many
candidate terms/parameter instances and OR-ing the verified output
is exact when at least one passes; complexity bound is external. -/
theorem finite_candidate_selector {X W : Type} (valid : X → W → Bool)
    (bit : W → Bool) (answer : X → Bool) (candidates : X → List W)
    (sound : ∀ x w, valid x w=true → bit w=answer x)
    (complete : ∀ x, ∃ w ∈ candidates x, valid x w=true) :
    ∀ x, (candidates x).any (fun w => valid x w && bit w) = answer x := by
  intro x
  cases h : answer x with
  | false =>
    have hn : ∀ w ∈ candidates x, (valid x w && bit w)=false := by
      intro w hw
      cases hv : valid x w
      · simp
      · have hb := sound x w hv
        simp [hb,h]
    exact List.any_eq_false.mpr (fun w hw => by simp [hn w hw])
  | true =>
    obtain ⟨w,hw,hv⟩ := complete x
    have hb := sound x w hv
    exact List.any_eq_true.mpr ⟨w,hw,by simp [hv,hb,h]⟩

#print axioms forced_endpoint_nat
#print axioms finite_candidate_selector
end RootStructural2575
