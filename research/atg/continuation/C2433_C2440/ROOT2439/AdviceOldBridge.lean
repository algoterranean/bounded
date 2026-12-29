import AdvicePaidPower
import BinaryPVLiteralGrammar

/-! The old two-sorted arithmetic for the actual uncountable full advice
hull. The old number sort is precisely the polynomial-magnitude elements
of the binary quotient. Every such element is the length of a represented
string, which is the nontrivial requirement for the historical compiler. -/
namespace ATG.AdviceNative2431
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVCut Filter
noncomputable section
set_option maxHeartbeats 1800000
abbrev HCar (U : Ultrafilter Nat) := (fullHull U).Carrier

def Small (U : Ultrafilter Nat) (r : Seq) : Prop :=
  ∃ k : Nat, ∀ᶠ m in (U : Filter Nat), r m ≤ (m+2)^k

theorem small_rep (U : Ultrafilter Nat) {r : Seq} (h : Small U r) :
    represented U r := by
  obtain ⟨k,hk⟩ := h
  let s : Seq := fun m => min (r m) ((m+2)^k)
  exact represented_equiv U (core_represented U (.advice s ⟨k,fun _ => Nat.min_le_right _ _⟩))
    (hk.mono (fun m h => (Nat.min_eq_left h).symm))

theorem small_congr (U : Ultrafilter Nat) {r s : Seq} (h : Small U r)
    (e : ∀ᶠ m in (U : Filter Nat), s m = r m) : Small U s := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,(hk.and e).mono (fun m h => by rw [h.2]; exact h.1)⟩

theorem small_const (U : Ultrafilter Nat) (c : Nat) : Small U (fun _ => c) := by
  obtain ⟨k,hk⟩ := PolyMag.constant c
  exact ⟨k,Filter.Eventually.of_forall hk⟩

theorem small_add (U : Ultrafilter Nat) {r s : Seq} (hr : Small U r) (hs : Small U s) :
    Small U (fun m => r m+s m) := by
  obtain ⟨k,hk⟩ := hr
  obtain ⟨l,hl⟩ := hs
  refine ⟨k+l+1,(hk.and hl).mono ?_⟩
  intro m h
  have hk' : (m+2)^k ≤ (m+2)^(k+l) := Nat.pow_le_pow_right (by omega) (by omega)
  have hl' : (m+2)^l ≤ (m+2)^(k+l) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_succ]
  calc
    r m+s m ≤ (m+2)^(k+l)*2 := by omega
    _ ≤ (m+2)^(k+l)*(m+2) := Nat.mul_le_mul_left _ (by omega)

theorem small_mul (U : Ultrafilter Nat) {r s : Seq} (hr : Small U r) (hs : Small U s) :
    Small U (fun m => r m*s m) := by
  obtain ⟨k,hk⟩ := hr
  obtain ⟨l,hl⟩ := hs
  exact ⟨k+l,(hk.and hl).mono (fun m h => by rw [Nat.pow_add]; exact Nat.mul_le_mul h.1 h.2)⟩

/-- A family of unary-power clocks, with length at least the given
fixed polynomial in the seed length. Each is a fixed formed term. -/
def baseClock : Seq := fun m => 2*(seed m+1)
theorem baseClock_rep (U : Ultrafilter Nat) : represented U baseClock := by
  apply represented_mul U (rep_const U 2)
  exact formed_rep U .succ (fun _ => seed) (fun _ => core_represented U .seed)
theorem baseClock_size (m : Nat) : (baseClock m).size = m+2 := by
  have he : baseClock m = 2^(m+1) := by
    unfold baseClock seed
    have := Nat.two_pow_pos m
    rw [Nat.sub_add_cancel (by omega),Nat.pow_succ,Nat.mul_comm]
  rw [he,Nat.size_pow]

def clockSeq : Nat → Seq
  | 0 => fun _ => 1
  | k+1 => fun m => smash (clockSeq k m) (baseClock m)

theorem clockSeq_rep (U : Ultrafilter Nat) : ∀ k, represented U (clockSeq k)
  | 0 => rep_const U 1
  | k+1 => by
    let r : Fin 2 → Seq := ![clockSeq k,baseClock]
    have h : ∀ j, represented U (r j) := by
      intro j
      cases j using Fin.cases
      · exact clockSeq_rep U k
      · rename_i j
        rw [Fin.eq_zero j]
        exact baseClock_rep U
    exact formed_rep U .smash r h

theorem clockSeq_size (m : Nat) : ∀ k, (m+2)^k ≤ (clockSeq k m).size
  | 0 => by simp [clockSeq]
  | k+1 => by
    simp only [clockSeq,smash,Nat.size_pow,baseClock_size,Nat.pow_succ]
    have h := Nat.mul_le_mul_right (m+2) (clockSeq_size m k)
    omega

theorem small_is_length (U : Ultrafilter Nat) {r : Seq} (h : Small U r) :
    ∃ s : Seq, represented U s ∧ ∀ᶠ m in (U : Filter Nat), (s m).size = r m := by
  obtain ⟨k,hk⟩ := h
  let s := clockSeq k
  have hs := clockSeq_rep U k
  have hr := small_rep U ⟨k,hk⟩
  refine ⟨fun m => G2420.pref (s m) (r m),(toGHull U).prefixRep hs hr,?_⟩
  exact hk.mono (fun m hm => by
    rw [G2428.size_bits]
    apply prefix_paid_length
    rw [←G2428.size_bits]
    exact hm.trans (clockSeq_size m k))

def OldNum (U : Ultrafilter Nat) :=
  {x : HCar U // Small U ((fullHull U).pick x).val}

def oldNumMk (U : Ultrafilter Nat) (r : Seq) (hr : Small U r) : OldNum U :=
  ⟨(fullHull U).qmk r (small_rep U hr),
    small_congr U hr ((fullHull U).pick_coord r (small_rep U hr))⟩

def numOf (U : Ultrafilter Nat) (x : HCar U) : OldNum U :=
  oldNumMk U (fun m => ((fullHull U).pick x).val m |>.size)
    (represented_size U ((fullHull U).pick x).property)

theorem numOf_surj (U : Ultrafilter Nat) : Function.Surjective (numOf U) := by
  intro x
  let H := fullHull U
  obtain ⟨s,hs,hsize⟩ := small_is_length U x.property
  refine ⟨H.qmk s hs,?_⟩
  apply Subtype.ext
  change H.qmk (fun m => ((H.pick (H.qmk s hs)).val m).size) _ = x.val
  rw [←H.pick_mk x.val]
  exact (H.mk_eq _ _ _ _).mpr (((H.pick_coord s hs).and hsize).mono
    (fun m hm => by rw [hm.1,hm.2]))

def oldModel (U : Ultrafilter Nat) : ATG.TwoSorted.Model where
  Num := OldNum U
  Str := HCar U
  zero := oldNumMk U (fun _ => 0) (small_const U 0)
  one := oldNumMk U (fun _ => 1) (small_const U 1)
  add := fun x y => oldNumMk U (fun m => ((fullHull U).pick x.val).val m+((fullHull U).pick y.val).val m)
    (small_add U x.property y.property)
  mul := fun x y => oldNumMk U (fun m => ((fullHull U).pick x.val).val m*((fullHull U).pick y.val).val m)
    (small_mul U x.property y.property)
  length := numOf U
  le := fun a b => (fullHull U).model.le a.val b.val
  bit := fun a b => (fullHull U).model.func ATG.BinaryPVGrammarBits.bitCode ![b,a.val] =
    (oldNumMk U (fun _ => 1) (small_const U 1)).val

/-- All fields are actual operations in the concrete full advice quotient. -/
def oldBridge (U : Ultrafilter Nat) :
    Bridge (fullHull U).model (oldModel U) where
  num := numOf U
  str := id
  mag := Subtype.val
  num_onto := numOf_surj U
  str_onto := fun x => ⟨x,rfl⟩
  str_inj := fun _ _ h => h
  mag_inj := fun _ _ h => Subtype.ext h
  zero_eq := rfl
  one_eq := by
    let H := fullHull U
    change H.model.func .succ (fun _ => H.qmk (fun _ => 0) _) = _
    exact H.func_coord .succ (fun _ => fun _ => 0) (fun _ => small_rep U (small_const U 0))
  len_num := fun x => rfl
  len_str := fun x => rfl
  add_eq := fun a b => rfl
  mul_eq := fun a b => rfl
  le_eq := fun _ _ => Iff.rfl
  bit_eq := fun _ _ => Iff.rfl

#print axioms small_rep
#print axioms small_add
#print axioms small_mul
#print axioms clockSeq_rep
#print axioms clockSeq_size
#print axioms small_is_length
#print axioms numOf_surj
#print axioms oldBridge
end
end ATG.AdviceNative2431
