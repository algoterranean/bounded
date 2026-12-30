import Std

namespace WindowSafety2671

def window (w : List Bool) (i k : Nat) : List Bool := (w.drop i).take k

def candidates (w : List Bool) (k : Nat) : List (List Bool) :=
  (List.range (w.length + 1)).map (fun i => window w i k)

theorem window_in_candidates (w : List Bool) (i k : Nat) (hi : i ≤ w.length) :
    window w i k ∈ candidates w k := by
  simp only [candidates,List.mem_map]
  exact ⟨i,List.mem_range.mpr (by omega),rfl⟩

theorem candidates_paid (w : List Bool) (k : Nat) :
    (candidates w k).length = w.length+1 := by simp [candidates]

theorem window_prefix_stable (w extra : List Bool) (i k : Nat)
    (h : i + k ≤ w.length) :
    window (w ++ extra) i k = window w i k := by
  simp only [window]
  rw [List.drop_append_of_le_length (by omega : i ≤ w.length)]
  rw [List.take_append_of_le_length]
  simp [List.length_drop]
  omega

/-- Decoder of a witness only, independent of raw formula and negative receipt. -/
def decode (accept : List Bool → Bool) (w : List Bool) (k : Nat) : Option (List Bool) :=
  (candidates w k).find? accept

theorem decode_complete (accept : List Bool → Bool) (w : List Bool) (i k : Nat)
    (hi : i ≤ w.length) (hit : accept (window w i k) = true) :
    ∃ v, decode accept w k = some v ∧ accept v = true := by
  have hm := window_in_candidates w i k hi
  have hx : ∃ x ∈ candidates w k, accept x = true := ⟨_,hm,hit⟩
  cases h : decode accept w k with
  | none =>
    have hn : (candidates w k).find? accept = none := h
    exact False.elim ((List.find?_eq_none.mp hn _ hm) hit)
  | some v =>
    exact ⟨v,rfl,List.find?_some (show (candidates w k).find? accept = some v from h)⟩

/-- Receipt implication is a mathematical premise checked by an ordinary
sound refutation checker of the bad implication formula in the native code. -/
theorem global_safety_transfer
    (R V : Nat → List Bool → List Bool → Prop)
    (accept : Nat → List Bool → Bool) (k : Nat → Nat)
    (projection : ∀ m f c w, R m f c → V m f w →
      ∃ i, i + k m ≤ w.length ∧ accept m (window w i (k m)) = true)
    (h : Nat → List Bool)
    (anchor_safe : ∃ N, ∀ m ≥ N, ∀ v,
      decode (accept m) (h m) (k m) = some v → accept m v ≠ true) :
    ∃ N, ∀ m ≥ N, ∀ f c, R m f c → ¬ V m f (h m) := by
  obtain ⟨N,hn⟩ := anchor_safe
  refine ⟨N,?_⟩
  intro m hm f c hr hv
  obtain ⟨i,hi,hit⟩ := projection m f c (h m) hr hv
  obtain ⟨v,hd,ha⟩ := decode_complete (accept m) (h m) i (k m) (by omega) hit
  exact hn m hm v hd ha

#print axioms window_in_candidates
#print axioms candidates_paid
#print axioms window_prefix_stable
#print axioms decode_complete
#print axioms global_safety_transfer

end WindowSafety2671
