import Std

/-! A concrete finite search operation. It may take exponentially many steps
in the binary length of its bound. Only its output bound is used below. -/
namespace PNP.Intuitionistic

/-- Search `0,...,b`; return `b+1` when there is no zero of `p`. -/
def boundedSearch (p : Nat → Nat) : Nat → Nat
  | 0 => if p 0 = 0 then 0 else 1
  | b + 1 =>
      let previous := boundedSearch p b
      if previous ≤ b then previous else if p (b + 1) = 0 then b + 1 else b + 2

theorem boundedSearch_spec (p : Nat → Nat) (b : Nat) :
    boundedSearch p b ≤ b + 1 ∧
      (boundedSearch p b ≤ b ↔ ∃ n, n ≤ b ∧ p n = 0) ∧
      (boundedSearch p b ≤ b → p (boundedSearch p b) = 0) := by
  induction b with
  | zero =>
      by_cases hp : p 0 = 0 <;> simp [boundedSearch, hp]
  | succ b ih =>
      by_cases hprev : boundedSearch p b ≤ b
      · rw [boundedSearch, if_pos hprev]
        exact ⟨by omega, ⟨fun _ => let ⟨n, hn, hp⟩ := ih.2.1.mp hprev
                                   ⟨n, by omega, hp⟩,
                             fun _ => by omega⟩, fun _ => ih.2.2 hprev⟩
      · rw [boundedSearch, if_neg hprev]
        by_cases hp : p (b + 1) = 0
        · rw [if_pos hp]
          exact ⟨by omega, ⟨fun _ => ⟨b + 1, by omega, hp⟩, fun _ => by omega⟩,
            fun _ => hp⟩
        · rw [if_neg hp]
          refine ⟨by omega, ⟨fun h => by omega, ?_⟩, fun h => by omega⟩
          rintro ⟨n, hn, hpn⟩
          have hnb : n ≤ b := by
            have : n ≠ b + 1 := fun he => hp (he ▸ hpn)
            omega
          exact False.elim (hprev (ih.2.1.mpr ⟨n, hnb, hpn⟩))

theorem boundedSearch_le (p : Nat → Nat) (b : Nat) : boundedSearch p b ≤ b + 1 :=
  (boundedSearch_spec p b).1

theorem boundedSearch_found (p : Nat → Nat) (b : Nat) :
    boundedSearch p b ≤ b ↔ ∃ n, n ≤ b ∧ p n = 0 :=
  (boundedSearch_spec p b).2.1

theorem boundedSearch_zero (p : Nat → Nat) (b : Nat)
    (h : boundedSearch p b ≤ b) : p (boundedSearch p b) = 0 :=
  (boundedSearch_spec p b).2.2 h

theorem boundedSearch_all (p : Nat → Nat) (b : Nat) :
    b + 1 ≤ boundedSearch (fun n => if p n = 0 then 1 else 0) b ↔
      ∀ n, n ≤ b → p n = 0 := by
  constructor
  · intro h n hn
    by_cases hp : p n = 0
    · exact hp
    · have hf := (boundedSearch_found (fun n => if p n = 0 then 1 else 0) b).mpr
        ⟨n, hn, by simp [hp]⟩
      omega
  · intro h
    have hn : ¬ boundedSearch (fun n => if p n = 0 then 1 else 0) b ≤ b := by
      intro hs
      obtain ⟨n, hn, hp⟩ :=
        (boundedSearch_found (fun n => if p n = 0 then 1 else 0) b).mp hs
      simp [h n hn] at hp
    omega

end PNP.Intuitionistic
