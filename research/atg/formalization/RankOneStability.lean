import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! Actual integer sign matrices and one-spin energy flips. G1019 ordinary
geometric core only; circuit construction, model separation and PLS theory
are separate theorem obligations. -/
open scoped BigOperators
namespace ATG.RankOneStability

abbrev Spin (n : Nat) := Fin n → Int
abbrev Mat (n : Nat) := Fin n → Fin n → Int

def Signed (h : Spin n) : Prop := ∀ i, h i = -1 ∨ h i = 1

def SignRankOne (W : Mat n) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 1) ∧
  (∀ i j, W i j = W j i) ∧
  (∀ i, W i i = 1) ∧
  (∀ i j k l, W i j * W k l = W i l * W k j)

def Outer (h : Spin n) : Mat n := fun i j => h i * h j

theorem signed_sq {h : Spin n} (hs : Signed h) (i : Fin n) : h i * h i = 1 := by
  rcases hs i with hz | hz <;> simp [hz]

theorem outer_rankone {h : Spin n} (hs : Signed h) : SignRankOne (Outer h) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    unfold Outer
    rcases hs i with hi|hi <;> rcases hs j with hj|hj <;> simp [hi,hj]
  · intro i j
    exact Int.mul_comm _ _
  · intro i
    exact signed_sq hs i
  · intro i j k l
    unfold Outer
    ring

/-- Exact pivot recovery from literal rank-one minor identities. -/
theorem recover {W : Mat n} (hw : SignRankOne W) (p : Fin n) :
    ∃ h : Spin n, Signed h ∧ h p=1 ∧ Outer h = W := by
  let h : Spin n := fun i => W i p
  refine ⟨h,fun i => hw.1 i p,hw.2.2.1 p,?_⟩
  funext i j
  have hm := hw.2.2.2 i j p p
  rw [hw.2.2.1 p,mul_one,hw.2.1 p j] at hm
  exact hm.symm

def Local (A W : Mat n) : Prop := ∀ i, 0 ≤ ∑ j, A i j * W i j

def Energy (A : Mat n) (h : Spin n) : Int :=
  ∑ i, ∑ j, A i j * h i * h j

def Flip (h : Spin n) (k : Fin n) : Spin n :=
  fun i => if i=k then -(h i) else h i

theorem flip_signed {h : Spin n} (hs : Signed h) (k : Fin n) : Signed (Flip h k) := by
  intro i
  by_cases hi : i=k
  · subst i
    rcases hs k with hz|hz <;> simp [Flip, hz]
  · exact (by simpa [Flip,hi] using hs i)

theorem flip_at (h : Spin n) (k : Fin n) : Flip h k k = -(h k) := by simp [Flip]

theorem flip_of_ne (h : Spin n) {k i : Fin n} (hi : i≠k) : Flip h k i = h i := by simp [Flip,hi]

/-- A literal decomposition of the full ordered double energy sum into
unchanged nonincident terms plus its two incident orientations. -/
theorem energy_decompose (A : Mat n) (h : Spin n) (k : Fin n)
    (hd : ∀ i, A i i=0) (sym : ∀ i j, A i j=A j i) :
    Energy A h =
      (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, A i j * h i * h j)
      + 2 * (∑ j ∈ Finset.univ.erase k, A k j * h k * h j) := by
  classical
  unfold Energy
  rw [← Finset.sum_erase_add Finset.univ (fun i => ∑ j, A i j * h i * h j) (Finset.mem_univ k)]
  have hrow : (∑ j, A k j * h k * h j) =
      ∑ j ∈ Finset.univ.erase k, A k j * h k * h j := by
    rw [← Finset.sum_erase_add Finset.univ (fun j => A k j * h k * h j) (Finset.mem_univ k)]
    simp [hd k]
  rw [hrow]
  have houter :
      (∑ i ∈ Finset.univ.erase k, ∑ j, A i j * h i * h j) =
      ∑ i ∈ Finset.univ.erase k, ((∑ j ∈ Finset.univ.erase k, A i j * h i * h j) + A i k * h i * h k) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (Finset.sum_erase_add Finset.univ (fun j => A i j * h i * h j) (Finset.mem_univ k)).symm
  rw [houter,Finset.sum_add_distrib]
  have hsym : (∑ i ∈ Finset.univ.erase k, A i k * h i * h k) =
              ∑ j ∈ Finset.univ.erase k, A k j * h k * h j := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [sym i k]; ring
  rw [hsym];ring

theorem incident_eq (A : Mat n) (h : Spin n) (k : Fin n)
    (hd : ∀ i, A i i=0) :
    (∑ j ∈ Finset.univ.erase k, A k j * h k * h j) =
    ∑ j, A k j * Outer h k j := by
  rw [← Finset.sum_erase_add Finset.univ (fun j => A k j * Outer h k j) (Finset.mem_univ k)]
  simp only [Outer,hd k,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem flip_delta (A : Mat n) (h : Spin n) (k : Fin n)
    (hd : ∀ i, A i i=0) (sym : ∀ i j, A i j=A j i) :
    Energy A (Flip h k) - Energy A h = -4 * (∑ j, A k j * Outer h k j) := by
  classical
  rw [energy_decompose A (Flip h k) k hd sym,
      energy_decompose A h k hd sym]
  have hrest :
      (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, A i j * Flip h k i * Flip h k j) =
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, A i j * h i * h j := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [flip_of_ne h (Finset.ne_of_mem_erase hi),flip_of_ne h (Finset.ne_of_mem_erase hj)]
  have hinc :
      (∑ j ∈ Finset.univ.erase k, A k j * Flip h k k * Flip h k j) =
        -(∑ j ∈ Finset.univ.erase k, A k j * h k * h j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [flip_at,flip_of_ne h (Finset.ne_of_mem_erase hj)]
    ring
  rw [hrest,hinc,←incident_eq A h k hd];ring

theorem local_iff_flip (A : Mat n) (h : Spin n)
    (hd : ∀ i, A i i=0) (sym : ∀ i j, A i j=A j i) :
    Local A (Outer h) ↔ ∀ k, Energy A (Flip h k) ≤ Energy A h := by
  unfold Local
  constructor
  · intro hl k
    have h := flip_delta A h k hd sym
    have hh := hl k
    omega
  · intro hp k
    have h := flip_delta A h k hd sym
    have hh := hp k
    omega

theorem coordinate_stable_iff (A : Mat n) (p : Fin n)
    (hd : ∀ i, A i i=0) (sym : ∀ i j, A i j=A j i) :
    (∃ W : Mat n, SignRankOne W ∧ Local A W) ↔
    (∃ h : Spin n, Signed h ∧ ∀ k, Energy A (Flip h k) ≤ Energy A h) := by
  constructor
  · rintro ⟨W,hw,hl⟩
    obtain ⟨h,hs,_,he⟩ := recover hw p
    exact ⟨h,hs,(local_iff_flip A h hd sym).mp (he.symm ▸ hl)⟩
  · rintro ⟨h,hs,hp⟩
    exact ⟨Outer h,outer_rankone hs,(local_iff_flip A h hd sym).mpr hp⟩

/-- The local margin argument, for an actual gate incoming threshold H and
actual total outgoing contribution R. This rules out all spurious states,
not only one trajectory of the local dynamics. -/
theorem positive_margin (Q H R s : Int) (hq : 0 < Q) (hH : 1 ≤ H)
    (hR : -Q < R) (hs : s = -1 ∨ s = 1) (hstable : 0 ≤ s*(Q*H+R)) :
    s=1 := by
  have hmul : Q ≤ Q*H := by
    simpa using (mul_le_mul_of_nonneg_left hH (le_of_lt hq))
  rcases hs with hs|hs
  · rw [hs] at hstable
    omega
  · exact hs

theorem negative_margin (Q H R s : Int) (hq : 0 < Q) (hH : H ≤ -1)
    (hR : R < Q) (hs : s = -1 ∨ s = 1) (hstable : 0 ≤ s*(Q*H+R)) :
    s= -1 := by
  have hmul : Q*H ≤ -Q := by
    simpa using (mul_le_mul_of_nonneg_left hH (le_of_lt hq))
  rcases hs with hs|hs
  · exact hs
  · rw [hs] at hstable
    omega


/-- A genuine finite sign point is a literal Boolean vector in an integer chart. -/
def bitsToSpin (b : Fin n → Bool) : Spin n := fun i => if b i then 1 else -1

theorem bits_signed (b : Fin n → Bool) : Signed (bitsToSpin b) := by
  intro i
  cases h : b i <;> simp [bitsToSpin,h]

theorem signed_bits_image {h : Spin n} (hs : Signed h) :
    bitsToSpin (fun i => decide (h i = 1)) = h := by
  funext i
  rcases hs i with hi|hi <;> simp [bitsToSpin,hi]

/-- Genuine standard finite existence of a stable rank-one sign point,
not an assumed optimizer or any unproved finite-maximum premise. -/
theorem standard_total (A : Mat n) (hd : ∀ i, A i i=0) (sym : ∀ i j, A i j=A j i) :
    ∃ W : Mat n, SignRankOne W ∧ Local A W := by
  classical
  have hn : (Finset.univ : Finset (Fin n → Bool)).Nonempty :=
    ⟨fun _ => false,Finset.mem_univ _⟩
  obtain ⟨b,_,hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin n → Bool)) (fun b => Energy A (bitsToSpin b)) hn
  let h := bitsToSpin b
  have hs : Signed h := bits_signed b
  refine ⟨Outer h,outer_rankone hs,(local_iff_flip A h hd sym).mpr ?_⟩
  intro k
  have he := signed_bits_image (flip_signed hs k)
  have hg := hmax (fun i => decide (Flip h k i = 1)) (Finset.mem_univ _)
  rw [he] at hg
  exact hg

theorem threshold_forced (Q H R s : Int) (hq : 0<Q) (hH : H≠0)
    (hrlo : -Q<R) (hrhi : R<Q) (hs : s= -1 ∨ s=1)
    (hstable : 0 ≤ s*(Q*H+R)) : s=1 ↔ 0<H := by
  by_cases h : 0<H
  · have hh := positive_margin Q H R s hq (by omega) hrlo hs hstable
    simp [hh,h]
  · have hh := negative_margin Q H R s hq (by omega) hrhi hs hstable
    simp [hh,h]

theorem and_relative_truth (a b r : Int)
    (ha : a= -1 ∨ a=1) (hb : b= -1 ∨ b=1) (hr : r= -1 ∨ r=1) :
    0 < r*(a+b-r) ↔ r*a=1 ∧ r*b=1 := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hr with hr|hr <;>
    subst a <;> subst b <;> subst r <;> decide

theorem or_relative_truth (a b r : Int)
    (ha : a= -1 ∨ a=1) (hb : b= -1 ∨ b=1) (hr : r= -1 ∨ r=1) :
    0 < r*(a+b+r) ↔ r*a=1 ∨ r*b=1 := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hr with hr|hr <;>
    subst a <;> subst b <;> subst r <;> decide

#print axioms bits_signed
#print axioms signed_bits_image
#print axioms standard_total
#print axioms threshold_forced
#print axioms and_relative_truth
#print axioms or_relative_truth
#print axioms signed_sq
#print axioms outer_rankone
#print axioms recover
#print axioms flip_signed
#print axioms flip_at
#print axioms flip_of_ne
#print axioms energy_decompose
#print axioms incident_eq
#print axioms flip_delta
#print axioms local_iff_flip
#print axioms coordinate_stable_iff
#print axioms positive_margin
#print axioms negative_margin
end ATG.RankOneStability
