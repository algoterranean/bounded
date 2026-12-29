import Std

namespace L2110

-- A distinct key roster has no more members than a list covering it,
-- even if that list (the logged queries) contains duplicates or is unordered.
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

theorem fresh_key (keys blocked : List Nat)
    (hn : keys.Nodup) (hcount : blocked.length < keys.length) :
    ∃ k ∈ keys, k ∉ blocked := by
  classical
  apply Classical.byContradiction
  intro no
  have hc : ∀ k ∈ keys, k ∈ blocked := by
    intro k hk
    apply Classical.byContradiction
    intro h
    exact no ⟨k,hk,h⟩
  have h := nodup_cover_length keys blocked hn hc
  omega

-- An untouched address can be overwritten without changing earlier
-- transcripts; every actually queried address is protected by the hypothesis.
def write {α : Type} [DecidableEq α] (f : α → Bool) (a : α) (b : Bool) : α → Bool :=
  fun x => if x = a then b else f x

theorem overwrite_agrees {α : Type} [DecidableEq α]
    (f : α → Bool) (a : α) (b : Bool) (q : α) (h : q ≠ a) :
    write f a b q = f q := by simp [write,h]

theorem transcript_agrees {α : Type} [DecidableEq α]
    (f : α → Bool) (a : α) (b : Bool) (qs : List α)
    (h : ∀ q ∈ qs, q ≠ a) :
    qs.map (write f a b) = qs.map f := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq : q ≠ a := h q (by simp)
    have ht : ∀ q ∈ qs, q ≠ a := by
      intro x hx
      exact h x (by simp [hx])
    simp [overwrite_agrees f a b q hq, ih ht]

-- All accessible past tables below a gap have smaller direct/transitive
-- dependency bound. Future reserved addresses above the query bound cannot
-- be touched.
theorem gap_excludes_future (q bound future : Nat)
    (hq : q ≤ bound) (hf : bound < future) : q ≠ future := by omega

theorem dependency_below_target (dep past gap target : Nat)
    (h1 : dep ≤ past) (h2 : past < gap) (h3 : gap ≤ target) :
    dep < target := by omega

theorem robust_padding_upper (n j c k : Nat) (hn : 1 ≤ n)
    (hc : k*c ≤ j) : (n^k)^c ≤ n^j := by
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right hn hc

#print axioms nodup_cover_length
#print axioms fresh_key
#print axioms overwrite_agrees
#print axioms transcript_agrees
#print axioms gap_excludes_future
#print axioms dependency_below_target
#print axioms robust_padding_upper
end L2110
