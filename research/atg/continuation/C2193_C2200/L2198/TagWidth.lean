import Std

namespace L2198

-- The two clauses use actual opposite signs of the shared highest guard.
def tagPair (s a v : Bool) : Bool :=
  ((a == s) || v) && ((a == s) || !v)

theorem tagPair_exact (s a v : Bool) :
    tagPair s a v = true ↔ a = s := by
  cases s <;> cases a <;> cases v <;> decide

-- Actual third clause (v=0 OR a₀≠s₀) fixes the guard once the pairs hold.
def tagOK {m : Nat} (s a : Fin (m+1) → Bool) (v : Bool) : Prop :=
  (∀ i, tagPair (s i) (a i) v = true) ∧
  ((!v) || !(a 0 == s 0)) = true

theorem tagOK_exact {m : Nat} (s a : Fin (m+1) → Bool) (v : Bool) :
    tagOK s a v ↔ a = s ∧ v = false := by
  constructor
  · intro h
    have he : a = s := funext fun i => (tagPair_exact (s i) (a i) v).mp (h.1 i)
    subst a
    have hv := h.2
    cases v <;> simp_all [tagOK]
  · rintro ⟨he,hv⟩
    rw [he,hv]
    exact ⟨fun i => (tagPair_exact (s i) (s i) false).mpr rfl, by simp⟩

-- Core satisfaction is independent of the tag projection.
theorem tagged_witness {X : Type} {m : Nat} (core : X → Prop)
    (x : X) (s a : Fin (m+1) → Bool) :
    (core x ∧ tagOK s a false) ↔ core x ∧ a = s := by
  rw [tagOK_exact]
  simp

-- A finite advice roster covering every positive core with an honest
-- solved-region positive tag suffices for exact decision.
theorem advice_cover {X Y : Type} (sat : X → Prop) (accept : X → Y → Prop)
    (tags : List Y)
    (sound : ∀ x y, accept x y → sat x)
    (cover : ∀ x, sat x → ∃ y ∈ tags, accept x y) (x : X) :
    (∃ y ∈ tags, accept x y) ↔ sat x := by
  constructor
  · rintro ⟨y,_,h⟩
    exact sound x y h
  · exact cover x

-- Centered exponent box injection under residue modulus 2d+1.
-- a,b are exponent+d; equal centered residues imply equal coordinates.
theorem centered_residue_inj (d a b : Nat) (ha : a ≤ 2*d) (hb : b ≤ 2*d)
    (h : a % (2*d+1) = b % (2*d+1)) : a = b := by
  simpa [Nat.mod_eq_of_lt (show a < 2*d+1 by omega),
    Nat.mod_eq_of_lt (show b < 2*d+1 by omega)] using h

-- Quantitative budget corollary once the cited GLN rank theorem and
-- algebraic factorization rank bound are supplied. No new rank axiom.
theorem width_budget (N rank width inflate loss : Nat)
    (hGLN : N ≤ rank*loss) (hfactor : rank ≤ width*inflate) :
    N ≤ width*inflate*loss :=
  Nat.le_trans hGLN (Nat.mul_le_mul_right loss hfactor)

-- In a clean induced block GLN needs loss with log block size, which is
-- monotonically bounded by the original block loss.
theorem clean_block_budget (S rank width lossS lossN : Nat)
    (hGLN : S ≤ rank*lossS) (hRank : rank ≤ width) (hLoss : lossS ≤ lossN) :
    S ≤ width*lossN :=
  Nat.le_trans hGLN (Nat.mul_le_mul hRank hLoss)

-- Given the independent-set lower bound N²≤α(2E+N) from the
-- random-order/Turán argument, substitute the checked modular-rank cap.
theorem confusion_budget (N E indep width loss : Nat)
    (hGraph : N*N ≤ indep*(2*E+N)) (hGLN : indep ≤ width*loss) :
    N*N ≤ width*loss*(2*E+N) :=
  Nat.le_trans hGraph (Nat.mul_le_mul_right _ hGLN)

#print axioms tagPair_exact
#print axioms tagOK_exact
#print axioms tagged_witness
#print axioms advice_cover
#print axioms centered_residue_inj
#print axioms width_budget
#print axioms clean_block_budget
#print axioms confusion_budget
end L2198
