import Std
namespace ROOT1687

def capBranch (d bits : Nat) (rest : Bool) : Bool :=
  if d = 0 then false else if bits ≤ d then true else rest

-- The only branch used in the cofinal model; no total variable exponent term.
theorem cap_accept (d bits : Nat) (rest : Bool)
    (hd : d ≠ 0) (hb : bits ≤ d) : capBranch d bits rest = true := by
  simp [capBranch, hd, hb]

-- Elementary standard proof of the direct first-branch bound.
theorem bound_from_bits (L bits d base : Nat)
    (hL : L ≤ 2^bits) (hbd : bits ≤ d) (hb : 2 ≤ base) :
    L ≤ base^d := by
  have h1 : 2^bits ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hbd
  have h2 : 2^d ≤ base^d := Nat.pow_le_pow_left hb d
  exact Nat.le_trans hL (Nat.le_trans h1 h2)

-- A fixed verifier with EF mode and explicit feasible fuel is sound and
-- complete on the represented domain if the model supplies all EF proofs.
theorem verifier_equivalence {F Z T : Type}
    (Unsat : F → Prop) (EF : F → Z → Prop)
    (fuel : F → Z → T → Prop) (boundZ : Z → Prop) (boundT : T → Prop)
    (complete : ∀ f, Unsat f → ∃ z, EF f z)
    (sound : ∀ f z, EF f z → Unsat f)
    (fuelExists : ∀ f z, ∃ t, fuel f z t)
    (bz : ∀ z, boundZ z) (bt : ∀ t, boundT t)
    (f : F) :
    Unsat f ↔ ∃ z t, boundZ z ∧ boundT t ∧ EF f z ∧ fuel f z t := by
  constructor
  · intro hf
    obtain ⟨z,hz⟩ := complete f hf
    obtain ⟨t,ht⟩ := fuelExists f z
    exact ⟨z,t,bz z,bt t,hz,ht⟩
  · rintro ⟨z,_,_,_,hz,_⟩
    exact sound f z hz

-- The same witness equivalence can be bounded by one represented numerical
-- constant when every represented witness length is bounded by it.
theorem const_certificate {F Z : Type} (Unsat : F → Prop)
    (Check : F → Z → Prop) (len : Z → Nat) (B : Nat)
    (complete : ∀ f, Unsat f → ∃ z, Check f z)
    (sound : ∀ f z, Check f z → Unsat f) (bounds : ∀ z, len z ≤ B)
    (f : F) : Unsat f ↔ ∃ z, len z ≤ B ∧ Check f z := by
  constructor
  · intro hf
    obtain ⟨z,hz⟩ := complete f hf
    exact ⟨z,bounds z,hz⟩
  · rintro ⟨z,_,hz⟩
    exact sound f z hz

#print axioms cap_accept
#print axioms bound_from_bits
#print axioms verifier_equivalence
#print axioms const_certificate
end ROOT1687
