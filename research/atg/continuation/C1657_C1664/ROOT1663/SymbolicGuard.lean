import Std
namespace ROOT1663

theorem terminal_existence_negative
    {Prefix W : Type} (Sat : W → Prop) (PrefixOK : Prefix → Prop)
    (Extend : Prefix → W → Prop)
    (noFull : ∀ h w, PrefixOK h → Sat w → ¬ Extend h w)
    (guard : ∃ h, PrefixOK h ∧ ∀ w, Sat w → Extend h w) :
    ¬ ∃ w, Sat w := by
  rintro ⟨w, hw⟩
  obtain ⟨h, hp, hs⟩ := guard
  exact noFull h w hp hw (hs w hw)

theorem prefix_guard_proof_sound
    {C W Prefix : Type} (ProofCheck : C → Prop)
    (Sat : W → Prop) (PrefixOK : Prefix → Prop)
    (Extend : Prefix → W → Prop)
    (sound : ∀ c, ProofCheck c → ∃ h, PrefixOK h ∧ ∀ w, Sat w → Extend h w)
    (noFull : ∀ h w, PrefixOK h → Sat w → ¬ Extend h w)
    (c : C) (hc : ProofCheck c) : ¬ ∃ w, Sat w :=
  terminal_existence_negative Sat PrefixOK Extend noFull (sound c hc)

theorem portfolio_exclusion {C : Type}
    (Accept : C → Prop) (cost : C → Nat) (B : Nat)
    (none : ∀ c, cost c ≤ B → ¬ Accept c) :
    ∀ c, Accept c → B < cost c := by
  intro c hc
  by_cases h : cost c ≤ B
  · exact False.elim (none c h hc)
  · omega

theorem fresh_after_pass {F : Type} (sat yes : F → Prop)
    (q : F) (earlier : List F)
    (earlier_pass : ∀ x, x ∈ earlier → yes x → sat x)
    (hq : yes q) (bad : ¬ sat q) : q ∉ earlier := by
  intro hm
  exact bad (earlier_pass q hm hq)

#print axioms terminal_existence_negative
#print axioms prefix_guard_proof_sound
#print axioms portfolio_exclusion
#print axioms fresh_after_pass
end ROOT1663
