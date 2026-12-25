import Std

namespace ATG.EncodingCount

/-- Finite pigeonhole, via removing one target at each induction step.
The target list need not itself be duplicate-free. -/
theorem length_le_subset {A : Type} [DecidableEq A]
    (xs ys : List A) (nd : xs.Nodup)
    (sub : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have hh : head ∈ ys := sub head (by simp)
    have hsub : ∀ x, x ∈ tail → x ∈ ys.erase head := by
      intro x hx
      have hne : x ≠ head := by
        intro h
        apply hn
        simpa [h] using hx
      apply (List.mem_erase_of_ne hne).2
      exact sub x (List.mem_cons_of_mem head hx)
    have hl := ih (ys.erase head) ht hsub
    rw [List.length_erase_of_mem hh] at hl
    have hpos := List.length_pos_iff.mpr (List.ne_nil_of_mem hh)
    simp only [List.length_cons]
    omega

theorem nodup_map_of_inj {A B : Type} (f : A → B)
    (inj : ∀ a b, f a = f b → a = b) {xs : List A}
    (nd : xs.Nodup) : (xs.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply (List.nodup_iff_pairwise_ne.mp nd).imp
  intro a b hne heq
  exact hne (inj a b heq)

theorem finRange_nodup : ∀ n, (List.finRange n).Nodup := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x, _, heq⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero x heq
    · exact nodup_map_of_inj Fin.succ (fun _ _ h => Fin.succ_inj.mp h) ih

/-- An injective map of finite intervals entails the cardinal inequality. -/
theorem pigeonhole (f : Fin n → Fin m)
    (inj : ∀ a b, f a = f b → a = b) : n ≤ m := by
  have h := length_le_subset ((List.finRange n).map f) (List.finRange m)
    (nodup_map_of_inj f inj (finRange_nodup n)) (fun x _ => List.mem_finRange x)
  simpa using h

/-- Mixed-radix encoding, with no assumptions that either radix is nonzero. -/
def pack (p : Fin n × Fin m) : Fin (n*m) := ⟨p.1.val*m+p.2.val, by
  have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt p.1.isLt)
  rw [Nat.succ_mul] at h
  have hb := p.2.isLt
  omega⟩

def unpack (v : Fin (n*m)) : Fin n × Fin m := by
  have hm : 0 < m := by
    cases m with
    | zero => simp at v; exact Fin.elim0 v
    | succ m => omega
  exact (⟨v.val / m, (Nat.div_lt_iff_lt_mul hm).mpr v.isLt⟩,
    ⟨v.val % m, Nat.mod_lt _ hm⟩)

theorem unpack_pack (p : Fin n × Fin m) : unpack (pack p) = p := by
  have hm : 0 < m := Nat.zero_lt_of_lt p.2.isLt
  apply Prod.ext
  · apply Fin.ext
    change (p.1.val*m+p.2.val)/m = p.1.val
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt p.2.isLt]
    simp
  · apply Fin.ext
    change (p.1.val*m+p.2.val)%m = p.2.val
    rw [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt p.2.isLt]
    simp [Nat.mod_eq_of_lt p.2.isLt]

theorem pack_unpack (v : Fin (n*m)) : pack (unpack v) = v := by
  apply Fin.ext
  change (v.val/m)*m + v.val%m = v.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod _ _

/-- Incidences with a uniformly indexed lower witness set and an upper
capacity per encoded target. The decoder may be partial off the encoding
image: only injectivity of the combined target and slot is required. -/
theorem incidence_count (B L G U : Nat)
    (encode : Fin B × Fin L → Fin G × Fin U)
    (inj : ∀ a b, encode a = encode b → a = b) :
    B*L ≤ G*U := by
  let f : Fin (B*L) → Fin (G*U) := fun v => pack (encode (unpack v))
  apply pigeonhole f
  intro a b h
  have he := congrArg unpack h
  change unpack (pack (encode (unpack a))) =
    unpack (pack (encode (unpack b))) at he
  rw [unpack_pack, unpack_pack] at he
  have hu := inj _ _ he
  have hp := congrArg pack hu
  simpa only [pack_unpack] using hp

/-- Constructive left-decoder version. No product count inequality appears
as a hypothesis, and collisions in either coordinate alone are allowed. -/
theorem decoded_incidence_count (B L G U : Nat)
    (encode : Fin B × Fin L → Fin G × Fin U)
    (decode : Fin G × Fin U → Option (Fin B × Fin L))
    (recovers : ∀ p, decode (encode p) = some p) :
    B*L ≤ G*U := by
  apply incidence_count B L G U encode
  intro a b h
  have hd := congrArg decode h
  rw [recovers, recovers] at hd
  exact Option.some.inj hd

end ATG.EncodingCount
#print axioms ATG.EncodingCount.decoded_incidence_count
