import Std
namespace D2714

-- A common first-hit coverage event and local safety for a genuine
-- represented witness force a positive chosen row for the fixed slot.
theorem local_positive {W:Type}(Valid:W→Prop)(actual:W)
    (ha:Valid actual)(hit:Option (Bool×W))
    (cover:hit.isSome=true)
    (proofPos:∀ w,hit=some (true,w)→Valid w)
    (safe:∀ w,hit=some (false,w)→¬Valid actual):
    ∃ w,hit=some (true,w) ∧ Valid w:=by
  cases hh:hit with
  | none=>simp [hh] at cover
  | some bw=>
    rcases bw with ⟨b,w⟩
    cases b
    · exact False.elim (safe w hh ha)
    · exact ⟨w,rfl,proofPos w hh⟩

-- Extraction from one fixed bounded prefix only needs cofinal
-- common coverage/safety for each single fixed row; a global
-- saturated checker is not used.
theorem cofinal_extract {W:Type}(n:Nat→Nat)(hit:Nat→Option (Bool×W))
    (valid:Nat→W→Prop)(actual:Nat→W)
    (hactual:∀ m,valid (n m) (actual m))
    (growth:∀ N,∃ M,∀ m,M≤m→N≤n m)
    (event:∀ M,∃ m≥M, (hit m).isSome=true ∧
      (∀ w,hit m=some (true,w)→valid (n m) w) ∧
      (∀ w,hit m=some (false,w)→¬valid (n m) (actual m))):
    ∀ N,∃ m,N≤n m ∧ ∃ w,hit m=some (true,w) ∧ valid (n m) w:=by
  intro N
  obtain ⟨M,hM⟩:=growth N
  obtain ⟨m,hm,hc,hp,hs⟩:=event M
  exact ⟨m,hM m hm,local_positive (valid (n m)) (actual m) (hactual m) (hit m) hc hp hs⟩

-- Fixed-row extraction preserves infinitely many distinct base
-- seeds even if a bounded bucket has many physical unary codes.
theorem unbounded_image (f:Nat→Nat)(S:Nat→Prop)
    (growth:∀ N,∃ M,∀ m,M≤m→N≤f m)
    (unbounded:∀ M,∃ m≥M,S m):
    ∀ N,∃ m,N≤f m ∧ S m:=by
  intro N
  obtain ⟨M,hM⟩:=growth N
  obtain ⟨m,hm,hS⟩:=unbounded M
  exact ⟨m,hM m hm,hS⟩

#print axioms local_positive
#print axioms cofinal_extract
#print axioms unbounded_image
end D2714
