import Mathlib.Algebra.BigOperators.Ring.Finset
namespace ATG.Perfect2871

-- History is stored in reverse order. At each remaining round the
-- Boolean children are summed, while the verifier can query ANY field point.
def suffixSum {A R : Type*} [Add R] (zero one : A)
    (value : List A → R) : Nat → List A → R
  | 0, h => value h
  | n+1, h => suffixSum zero one value n (zero::h) +
                  suffixSum zero one value n (one::h)

def allAccept {A R : Type*} [Add R] (zero one : A)
    (claim value : List A → R) : Nat → List A → Prop
  | 0, h => claim h = value h
  | n+1, h =>
    claim h = claim (zero::h) + claim (one::h) ∧
    ∀ r : A, allAccept zero one claim value n (r::h)

-- Perfect universal acceptance forces the *exact* residual at every
-- history, not merely with high probability on random histories.
theorem exact {A R : Type*} [Add R] (zero one : A)
    (claim value : List A → R) (n : Nat) (h : List A)
    (ok : allAccept zero one claim value n h) :
    claim h = suffixSum zero one value n h := by
  induction n generalizing h with
  | zero => exact ok
  | succ n ih =>
    have step := ok.1
    rw [ih (zero::h) (ok.2 zero), ih (one::h) (ok.2 one)] at step
    exact step

theorem exactResponse {A R : Type*} [Add R] (zero one : A)
    (claim value : List A → R) (n : Nat) (h : List A)
    (ok : allAccept zero one claim value (n+1) h) (r : A) :
    claim (r::h) = suffixSum zero one value n (r::h) :=
  exact zero one claim value n (r::h) (ok.2 r)

theorem exactAlong {A R : Type*} [Add R] (zero one : A)
    (claim value : List A → R) (n : Nat) (h future : List A)
    (ok : allAccept zero one claim value (n+future.length) h) :
    claim (future.reverse ++ h) =
      suffixSum zero one value n (future.reverse ++ h) := by
  induction future generalizing h with
  | nil => simpa using exact zero one claim value n h (by simpa using ok)
  | cons r tail ih =>
    have hr : allAccept zero one claim value (n+tail.length) (r::h) := by
      have hh : allAccept zero one claim value ((n+tail.length)+1) h := by
        simpa [Nat.add_assoc] using ok
      exact hh.2 r
    simpa [List.reverse_cons, List.append_assoc] using ih (r::h) hr

-- Forgetting the proof length would not establish a complexity separation:
-- record it explicitly. Every accepted proof decodes an exact count.
theorem countZeroCertificate {F P : Type*}
    (sizeF : F → Nat) (sizeP : P → Nat) (poly : Nat → Nat)
    (valid : F → P → Prop) (readCount : F → P → Nat) (count : F → Nat)
    (correct : ∀ f p, valid f p → readCount f p = count f)
    (bounded : ∀ f, ∃ p, valid f p ∧ sizeP p ≤ poly (sizeF f))
    (f : F) :
    count f = 0 ↔ ∃ p, sizeP p ≤ poly (sizeF f) ∧ valid f p ∧ readCount f p = 0 := by
  constructor
  · intro h
    obtain ⟨p, hp, hs⟩ := bounded f
    exact ⟨p, hs, hp, (correct f p hp).trans h⟩
  · rintro ⟨p, _, hp, hz⟩
    exact (correct f p hp).symm.trans hz

#print axioms exact
#print axioms exactResponse
#print axioms exactAlong
#print axioms countZeroCertificate
end ATG.Perfect2871
