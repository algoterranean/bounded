import Std

namespace L2118

def replicateBit (f : Nat → Bool) (j _copy : Nat) : Bool := f j

theorem replication_linear (f g : Nat → Bool) (j k : Nat) :
    replicateBit (fun i => xor (f i) (g i)) j k =
      xor (replicateBit f j k) (replicateBit g j k) := rfl

-- If a nonzero base coordinate has at least one untouched replica, no
-- vector supported on the leaked coordinates can equal its expansion.
theorem separated_replica (f : Nat → Bool) (leak : Nat → Nat → Bool)
    (j k : Nat) (hf : f j = true) (hzero : leak j k = false) :
    replicateBit f j k ≠ leak j k := by simp [replicateBit,hf,hzero]

theorem nodup_cover_length (keys blocked : List Nat)
    (hn : keys.Nodup) (hc : ∀ k ∈ keys, k ∈ blocked) :
    keys.length ≤ blocked.length := by
  induction keys generalizing blocked with
  | nil => simp
  | cons a keys ih =>
    have hna := List.nodup_cons.mp hn
    have ha : a ∈ blocked := hc a (by simp)
    have ht : ∀ k ∈ keys, k ∈ blocked.erase a := by
      intro k hk
      have hne : k ≠ a := by
        intro h
        subst k
        exact hna.1 hk
      exact (List.mem_erase_of_ne hne).2 (hc k (by simp [hk]))
    have hlen := ih (blocked.erase a) hna.2 ht
    have he := List.length_erase_of_mem ha
    have hb : 0 < blocked.length := by cases blocked <;> simp_all
    simp only [List.length_cons]
    omega

theorem untouched_copy (budget : Nat) (blocked : List Nat)
    (hlen : blocked.length ≤ budget) :
    ∃ k < budget+1, k ∉ blocked := by
  classical
  apply Classical.byContradiction
  intro no
  have hc : ∀ k ∈ List.range (budget+1), k ∈ blocked := by
    intro k hk
    apply Classical.byContradiction
    intro h
    exact no ⟨k,List.mem_range.mp hk,h⟩
  have := nodup_cover_length (List.range (budget+1)) blocked List.nodup_range hc
  simp at this
  omega

theorem replicated_not_supported (f : Nat → Bool)
    (leak : Nat → Nat → Bool) (j budget : Nat) (blocked : List Nat)
    (hf : f j = true) (hlen : blocked.length ≤ budget)
    (hs : ∀ k < budget+1, k ∉ blocked → leak j k = false) :
    ∃ k < budget+1, replicateBit f j k ≠ leak j k := by
  obtain ⟨k,hk,hu⟩ := untouched_copy budget blocked hlen
  exact ⟨k,hk,separated_replica f leak j k hf (hs k hk hu)⟩

-- Real-output versus independent-fair replacement, in doubled integer
-- masses. B_b is a fixed-bit NP predicate. Each one-block discrepancy
-- may have either sign; hybrid bound must cover both directions.
theorem hybrid_step (b0 b1 x0 x1 eps : Int)
    (h0lo : -2*eps ≤ 2*x0-b0) (h0hi : 2*x0-b0 ≤ 2*eps)
    (h1lo : -2*eps ≤ 2*x1-b1) (h1hi : 2*x1-b1 ≤ 2*eps) :
    -4*eps ≤ 2*(b0-x0+x1)-(b0+b1) ∧
      2*(b0-x0+x1)-(b0+b1) ≤ 4*eps := by omega

theorem hybrid_add (a b c e f : Int)
    (h1 : -e ≤ a-b ∧ a-b ≤ e)
    (h2 : -f ≤ b-c ∧ b-c ≤ f) :
    -(e+f) ≤ a-c ∧ a-c ≤ e+f := by omega

-- Accumulated finite survival bound under successive fair fresh signs.
theorem survival_chain (p : Nat → Nat) (r : Nat)
    (hs : ∀ i < r, p i ≤ 2*p (i+1)) :
    p 0 ≤ 2^r * p r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hi := ih (fun i h => hs i (by omega))
    have hstep := Nat.mul_le_mul_left (2^r) (hs r (by omega))
    exact Nat.le_trans hi (by simpa [Nat.pow_succ, Nat.mul_assoc] using hstep)

#print axioms replication_linear
#print axioms separated_replica
#print axioms nodup_cover_length
#print axioms untouched_copy
#print axioms replicated_not_supported
#print axioms hybrid_step
#print axioms hybrid_add
#print axioms survival_chain
end L2118
