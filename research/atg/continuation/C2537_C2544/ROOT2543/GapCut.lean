import Std
namespace Gap2543

/-- The cap closure operator is iterated only externally many times.
The argument is valid in an arbitrary ordered ambient domain. -/
def iter {L : Type} (H : L → L) (m : L) : Nat → L
  | 0 => m
  | k+1 => H (iter H m k)

def cone {L : Type} [LE L] (H : L → L) (m x : L) : Prop :=
  ∃ k, x ≤ iter H m k

theorem cone_initial {L : Type} [LE L]
    (trans : ∀ {a b c : L}, a ≤ b → b ≤ c → a ≤ c)
    (H : L → L) (m x y : L) (hxy : x ≤ y) (hy : cone H m y) :
    cone H m x := by
  obtain ⟨k,hk⟩ := hy
  exact ⟨k,trans hxy hk⟩

theorem cone_closed_F {L : Type} [LE L]
    (trans : ∀ {a b c : L}, a ≤ b → b ≤ c → a ≤ c)
    (F H : L → L) (mono : ∀ {x y}, x ≤ y → F x ≤ F y)
    (dom : ∀ x, F x ≤ H x) (m x : L) (hx : cone H m x) :
    cone H m (F x) := by
  obtain ⟨k,hk⟩ := hx
  exact ⟨k+1,trans (mono hk) (dom (iter H m k))⟩

/-- All members in the cofinal generated cut beyond the anchor are good if
each standard finite-iteration interval is good. -/
theorem cut_good {L : Type} [LE L] (H : L → L) (good : L → Prop) (m x : L)
    (windows : ∀ k n, m ≤ n → n ≤ iter H m k → good n)
    (hx : cone H m x) (hm : m ≤ x) : good x := by
  obtain ⟨k,hk⟩ := hx
  exact windows k x hm hk

theorem iter_in_closed {L : Type} (H : L → L) (I : L → Prop)
    (m : L) (hm : I m) (closed : ∀ n, I n → I (H n)) :
    ∀ k, I (iter H m k) := by
  intro k
  induction k with
  | zero => exact hm
  | succ k ih => exact closed _ ih

/-- Necessity of the finite-interval law for an initial H-closed cut. -/
theorem closed_cut_windows {L : Type} [LE L] (H : L → L) (I good : L → Prop)
    (m : L) (hm : I m) (closed : ∀ n, I n → I (H n))
    (initl : ∀ a b, a ≤ b → I b → I a)
    (allGood : ∀ n, I n → m ≤ n → good n) :
    ∀ k n, m ≤ n → n ≤ iter H m k → good n := by
  intro k n hmn hnk
  exact allGood n (initl n _ hnk (iter_in_closed H I m hm closed k)) hmn

/-- The actual least proof length at a maximizing formula is below the
length of any represented proof; hence EF completeness forces F closure. -/
theorem max_proof_closure {F P L : Type} [LE L]
    (I : L → Prop) (lenF : F → L) (lenP : P → L)
    (taut : F → Prop) (Proof : F → P → Prop) (maxMin : L → L)
    (initl : ∀ a b, a ≤ b → I b → I a)
    (maximizer : ∀ n, ∃ f, lenF f ≤ n ∧ taut f ∧
       ∀ p, Proof f p → maxMin n ≤ lenP p)
    (complete : ∀ f, I (lenF f) → taut f → ∃ p, I (lenP p) ∧ Proof f p) :
    ∀ n, I n → I (maxMin n) := by
  intro n hn
  obtain ⟨f,hf,ht,hmax⟩ := maximizer n
  obtain ⟨p,hp,hpr⟩ := complete f (initl _ _ hf hn) ht
  exact initl _ _ (hmax p hpr) hp

/-- A fixed single quasi bound cannot contain an H-closed cut when that
bound is itself no larger than the first obligatory closure step. -/
theorem strict_fixed_cap_impossible {L : Type} [LE L]
    (H : L → L) (I : L → Prop) (m B : L) (hm : I m)
    (closed : ∀ n, I n → I (H n))
    (bound : ∀ n, I n → n ≤ B)
    (overshoot : ¬ H (H m) ≤ B) : False := by
  exact overshoot (bound _ (closed _ (closed _ hm)))

/-- Reduction of finite common-witness window constraints to their largest
iteration/size indices. This is the logical input to external compactness. -/
theorem finite_window_merge {A : Type} (E : Nat → A → Prop)
    (large : Nat → A → Prop)
    (Edown : ∀ j k x, j ≤ k → E k x → E j x)
    (Ldown : ∀ i N x, i ≤ N → large N x → large i x)
    (n k : Nat) (w : A) (h : E k w ∧ large n w) :
    ∀ j i, j ≤ k → i ≤ n → E j w ∧ large i w := by
  intro j i hj hi
  exact ⟨Edown j k w hj h.1, Ldown i n w hi h.2⟩

#print axioms cone_initial
#print axioms cone_closed_F
#print axioms cut_good
#print axioms iter_in_closed
#print axioms closed_cut_windows
#print axioms max_proof_closure
#print axioms strict_fixed_cap_impossible
#print axioms finite_window_merge
end Gap2543
