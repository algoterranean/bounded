import Std
namespace PaidEF2727

/-- Padding costs are polynomial in formula plus one fixed anchor. A nonstandard
coefficient may absorb the anchor, while the exponent remains exterior fixed. -/
theorem factor_anchor (a n r : Nat) :
    (a+n+2)^r ≤ (a+1)^r * (n+2)^r := by
  have hh : a+n+2 ≤ (a+1)*(n+2) := by
    simp [Nat.add_mul,Nat.mul_add]
    omega
  calc
    (a+n+2)^r ≤ ((a+1)*(n+2))^r := Nat.pow_le_pow_left hh r
    _ = (a+1)^r*(n+2)^r := Nat.mul_pow _ _ _

theorem factor_coefficient (a n r c : Nat) :
    c*(a+n+2)^r ≤ (c*(a+1)^r)*(n+2)^r := by
  calc
    c*(a+n+2)^r ≤ c*((a+1)^r*(n+2)^r) := Nat.mul_le_mul_left c (factor_anchor a n r)
    _ = (c*(a+1)^r)*(n+2)^r := by rw [Nat.mul_assoc]

/-- Eventual short proofs plus a literal padding/projection interface yield
coefficient-paid boundedness for the SAME proof system. No verifier substitution. -/
theorem eventual_to_coeff
    (F P : Type) (size : F → Nat) (plen : P → Nat)
    (Taut : F → Prop) (Proof : F → P → Prop)
    (a k r c : Nat) (pad : F → F) (project : F → P → P)
    (late : ∀ f, a ≤ size f → Taut f →
      ∃ p, Proof f p ∧ plen p ≤ (size f+2)^k)
    (large : ∀ f, a ≤ size (pad f))
    (sat : ∀ f, Taut f → Taut (pad f))
    (transport : ∀ f p, Proof (pad f) p →
      plen p ≤ (size (pad f)+2)^k →
      Proof f (project f p) ∧ plen (project f p) ≤ c*(a+size f+2)^r) :
    ∃ C, ∀ f, Taut f → ∃ p, Proof f p ∧ plen p ≤ C*(size f+2)^r := by
  refine ⟨c*(a+1)^r,?_⟩
  intro f hf
  obtain ⟨p,hp,hb⟩ := late (pad f) (large f) (sat f hf)
  obtain ⟨hq,hqsize⟩ := transport f p hp hb
  exact ⟨project f p,hq,Nat.le_trans hqsize (factor_coefficient a (size f) r c)⟩

/-- A sound proof system, with the paid coefficient bound, supplies a genuine
bounded NP certificate for the tautology predicate (in the same model). -/
theorem proof_bound_certs
    (F P : Type) (size : F → Nat) (plen : P → Nat)
    (Taut : F → Prop) (Proof : F → P → Prop)
    (C r : Nat)
    (bound : ∀ f, Taut f → ∃ p, Proof f p ∧ plen p ≤ C*(size f+2)^r)
    (sound : ∀ f p, Proof f p → Taut f) :
    ∀ f, Taut f ↔ ∃ p, Proof f p ∧ plen p ≤ C*(size f+2)^r := by
  intro f
  exact ⟨bound f,fun ⟨p,hp,_⟩ => sound f p hp⟩

/-- A negative standard model can refute every coefficient simultaneously
if each fixed bound has a real standard hard tautology. -/
theorem no_coefficient
    (F P : Type) (size : F → Nat) (plen : P → Nat)
    (Taut : F → Prop) (Proof : F → P → Prop) (r : Nat)
    (hard : ∀ C, ∃ f, Taut f ∧ ∀ p, Proof f p → C*(size f+2)^r < plen p) :
    ¬ ∃ C, ∀ f, Taut f → ∃ p, Proof f p ∧ plen p ≤ C*(size f+2)^r := by
  intro h
  obtain ⟨C,hC⟩ := h
  obtain ⟨f,hf,hh⟩ := hard C
  obtain ⟨p,hp,hb⟩ := hC f hf
  exact Nat.not_lt_of_ge hb (hh p hp)

#print axioms factor_anchor
#print axioms factor_coefficient
#print axioms eventual_to_coeff
#print axioms proof_bound_certs
#print axioms no_coefficient
end PaidEF2727

namespace PaidEF2727
/-- Under the true-universal transfer, every externally named coefficient is
blocked by its own genuinely named standard hard tautology. An internally
existing coefficient is outside the standard image. -/
theorem internal_coefficient_nonstandard {M F P : Type}
    (named : Nat → M)
    (Taut : F → Prop) (Proof : F → P → Prop)
    (Bound : M → F → P → Prop)
    (hard : ∀ n, ∃ f, Taut f ∧ ∀ p, Proof f p → ¬ Bound (named n) f p)
    (c : M)
    (pos : ∀ f, Taut f → ∃ p, Proof f p ∧ Bound c f p) :
    ∀ n, c ≠ named n := by
  intro n he
  obtain ⟨f,hf,hh⟩ := hard n
  obtain ⟨p,hp,hb⟩ := pos f hf
  rw [he] at hb
  exact hh p hp hb

#print axioms internal_coefficient_nonstandard
end PaidEF2727
