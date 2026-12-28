import Std
namespace ROOT1359

theorem relative_negative {W V : Type} (sat : W → Prop)
    (target : Nat → V → Prop) (m : Nat) (guard : Prop)
    (hg : guard) (omission : ∀ n, m ≤ n → ∀ v, ¬target n v)
    (transport : ∀ w, guard → sat w → ∃ n v, m ≤ n ∧ target n v) :
    ∀ w, ¬sat w := by
  intro w hw
  obtain ⟨n,v,hn,hv⟩ := transport w hg hw
  exact omission n hn v hv

theorem menu_relative_negative {H W V : Type}
    (menu : List H) (B : H → Prop) (sat : W → Prop)
    (target : Nat → V → Prop) (m : Nat)
    (hit : ∃ h ∈ menu, B h)
    (omission : ∀ n, m ≤ n → ∀ v, ¬target n v)
    (transport : ∀ h w, B h → sat w → ∃ n v, m ≤ n ∧ target n v) :
    ∀ w, ¬sat w := by
  obtain ⟨h,_,hb⟩ := hit
  exact relative_negative sat target m (B h) hb omission (transport h)

theorem menu_failure_future {H W V : Type}
    (menu : List H) (B : H → Prop) (sat : W → Prop)
    (target : Nat → V → Prop) (m : Nat) (w : W)
    (hit : ∃ h ∈ menu, B h) (valid : sat w)
    (transport : ∀ h w, B h → sat w → ∃ n v, m ≤ n ∧ target n v) :
    ∃ n v, m ≤ n ∧ target n v := by
  obtain ⟨h,_,hb⟩ := hit
  exact transport h w hb valid

#print axioms relative_negative
#print axioms menu_relative_negative
#print axioms menu_failure_future
end ROOT1359
