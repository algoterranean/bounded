import Std
namespace ATGRoot1783

-- Fix all fresh coins (independent of the discarded nonce). Each orbit
-- then offers one decoder output, even if orbit choice depends on nonce.
theorem success_in_candidates {Nonce Orbit Witness : Type}
    (orbits : List Orbit) (sample : Orbit → Witness)
    (decode : Witness → Nonce) (choose : Nonce → Orbit)
    (hmem : ∀ n, choose n ∈ orbits) (n : Nonce)
    (hsucc : decode (sample (choose n)) = n) :
    n ∈ orbits.map (fun o => decode (sample o)) := by
  apply List.mem_map.mpr
  exact ⟨choose n, hmem n, hsucc⟩

theorem candidate_count {Nonce Orbit Witness : Type}
    (orbits : List Orbit) (sample : Orbit → Witness)
    (decode : Witness → Nonce) :
    (orbits.map (fun o => decode (sample o))).length = orbits.length := by
  simp

theorem success_cover {Nonce Orbit Witness : Type}
    (orbits : List Orbit) (sample : Orbit → Witness)
    (decode : Witness → Nonce) (choose : Nonce → Orbit)
    (hmem : ∀ n, choose n ∈ orbits) :
    ∃ candidates : List Nonce, candidates.length = orbits.length ∧
      ∀ n, decode (sample (choose n)) = n → n ∈ candidates := by
  exact ⟨orbits.map (fun o => decode (sample o)), candidate_count orbits sample decode,
    fun n h => success_in_candidates orbits sample decode choose hmem n h⟩

theorem mixed_orbit_bound (orbits leakBits nonceBits : Nat)
    (hleak : orbits ≤ 2^leakBits) (hmargin : leakBits < nonceBits) :
    orbits < 2^nonceBits := by
  have hpow : 2^leakBits < 2^nonceBits := Nat.pow_lt_pow_right (by decide) hmargin
  exact Nat.lt_of_le_of_lt hleak hpow

#print axioms success_in_candidates
#print axioms candidate_count
#print axioms success_cover
#print axioms mixed_orbit_bound
end ATGRoot1783
