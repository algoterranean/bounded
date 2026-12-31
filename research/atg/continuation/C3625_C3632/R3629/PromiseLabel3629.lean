import Std
namespace R3629

structure Request (α : Type) where
  key : α
  label : Bool
  valid : Bool

def firstLabel [DecidableEq α] (x : α) : List (Request α) → Option Bool
  | [] => none
  | q::qs => if q.valid = true ∧ q.key = x then some q.label else firstLabel x qs

def Consistent (qs : List (Request α)) : Prop :=
  ∀ q ∈ qs, ∀ r ∈ qs, q.valid = true → r.valid = true →
    q.key = r.key → q.label = r.label

theorem tailConsistent {q : Request α} {qs : List (Request α)}
    (h : Consistent (q::qs)) : Consistent qs := by
  intro a ha b hb hv hw hk
  exact h a (by simp [ha]) b (by simp [hb]) hv hw hk

theorem firstLabel_correct [DecidableEq α] {qs : List (Request α)}
    (h : Consistent qs) {r : Request α} (hr : r ∈ qs) (hv : r.valid = true) :
    firstLabel r.key qs = some r.label := by
  induction qs with
  | nil => simp at hr
  | cons q qs ih =>
    by_cases hh : q.valid = true ∧ q.key = r.key
    · have hl := h q (by simp) r hr hh.1 hv hh.2
      simp [firstLabel,hh,hl]
    · have htail : r ∈ qs := by
        rcases List.mem_cons.mp hr with he | ht
        · subst q; exact False.elim (hh ⟨hv,rfl⟩)
        · exact ht
      simpa [firstLabel,hh] using ih (tailConsistent h) htail

theorem firstLabel_append [DecidableEq α] {x : α} {qs rs : List (Request α)} {b : Bool}
    (h : firstLabel x qs = some b) : firstLabel x (qs++rs) = some b := by
  induction qs with
  | nil => simp [firstLabel] at h
  | cons q qs ih =>
    by_cases hh : q.valid = true ∧ q.key=x
    · simpa [firstLabel,hh] using h
    · simpa [firstLabel,hh] using ih (by simpa [firstLabel,hh] using h)

theorem pair_consistent (V : α → Bool → β → Bool)
    (hdis : ∀ x a b u v, V x a u = true → V x b v = true → a = b)
    (qs : List (Request α))
    (hs : ∀ q ∈ qs, q.valid = true → ∃ w, V q.key q.label w = true) : Consistent qs := by
  intro a ha b hb hv hw hk
  obtain ⟨u,hu⟩ := hs a ha hv
  obtain ⟨v,hv'⟩ := hs b hb hw
  rw [←hk] at hv'
  exact hdis a.key a.label b.label u v hu hv'

theorem poly_reply_bound (d n k : Nat) (h : (d+2)^k ≤ 2^d) :
    (d+2)^k ≤ (n+2)^d :=
  Nat.le_trans h (Nat.pow_le_pow_left (by omega) _)

end R3629
#print axioms R3629.tailConsistent
#print axioms R3629.firstLabel_correct
#print axioms R3629.firstLabel_append
#print axioms R3629.pair_consistent
#print axioms R3629.poly_reply_bound
