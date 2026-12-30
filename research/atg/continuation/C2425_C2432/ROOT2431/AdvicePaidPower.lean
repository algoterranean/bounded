import AdviceInductionBridge
import BinaryPVBaseAxioms

/-! Exact formed power paid by a physically represented word length.
The code recurses on the *bits* of its clock argument, not its numerical
magnitude. This supplies the power closure needed for pack construction. -/
namespace ATG.AdviceNative2431
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCut Filter
noncomputable section
set_option maxHeartbeats 1200000

def powerStep : Code 3 := .compose (mul (.var 0) (.var 2))
def powerBound : Code 2 := .compose (sh (.var 1) (.var 0))
def paidPower : Code 2 := .notation (.compose one) powerStep powerStep powerBound

theorem paidPower_bound (t a : Nat) : a^t.size ≤ 2^(a.size*t.size) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_size_self a).le _

theorem paidPower_exact (t a : Nat) :
    evalCode paidPower (push t (fun _ => a)) = a^t.size := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t=0
    · subst t
      change recValue _ _ _ _ (tail (push 0 (fun _ => a))) 0 = _
      rw [push_tail,recValue_zero]
      · rw [Nat.size_zero,Nat.pow_zero]; rfl
      · change 1 ≤ 2^(a.size * (0:Nat).size)
        simp
    · have hs : t.size=(t/2).size+1 := by simpa [msp] using size_half t ht
      have hprev := ih (t/2) (by omega)
      change recValue _ _ _ _ (tail (push t (fun _ => a))) t = _
      rw [push_tail,recValue,dif_neg ht]
      have he : recValue (evalCode (.compose one)) (evalCode powerStep) (evalCode powerStep)
          (evalCode powerBound) (fun _ => a) (t/2) = a^(t/2).size := by
        simpa only [paidPower,evalCode,push_tail,push_zero] using hprev
      simp only [he,ite_self]
      change capValue (a^(t/2).size*a) (2^(a.size*t.size)) = a^t.size
      rw [←Nat.pow_succ]; change capValue (a^((t/2).size+1)) (2^(a.size*t.size)) = a^t.size; rw [←hs]
      exact capValue_eq (paidPower_bound t a)

theorem represented_powLen (U : Ultrafilter Nat) {a t : Seq}
    (ha : represented U a) (ht : represented U t) :
    represented U (fun m => a m ^ (t m).size) := by
  let r : Fin 2 → Seq := ![t,a]
  have hr : ∀ j, represented U (r j) := by
    intro j
    cases j using Fin.cases
    · exact ht
    · rename_i k
      rw [Fin.eq_zero k]
      exact ha
  have hrep := formed_rep U paidPower r hr
  apply represented_equiv U hrep
  apply Filter.Eventually.of_forall
  intro m
  rw [←paidPower_exact (t m) (a m)]
  congr 1
  funext j
  cases j using Fin.cases
  · rfl
  · rename_i k
    rw [Fin.eq_zero k]
    rfl

theorem represented_powLen_G (U : Ultrafilter Nat) {a t : Seq}
    (ha : represented U a) (ht : represented U t) :
    represented U (fun m => a m ^ G2420.bits (t m)) := by
  simpa only [G2428.size_bits] using represented_powLen U ha ht

theorem bits_div_pow (t k : Nat) :
    G2420.bits (t/2^k) = G2420.bits t - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,←Nat.div_div_eq_div_mul]
    by_cases h : t/2^k=0
    · rw [h] at ih ⊢
      simp only [Nat.zero_div,G2420.bits_zero] at ih ⊢
      omega
    · rw [G2420.bits_half _ (Nat.pos_of_ne_zero h),ih]
      omega

theorem prefix_paid_length (t k : Nat) (h : k ≤ G2420.bits t) :
    G2420.bits (G2420.pref t k) = k := by
  unfold G2420.pref
  rw [bits_div_pow]
  omega

theorem represented_paid_power (U : Ultrafilter Nat) {a k t : Seq}
    (ha : represented U a) (hk : represented U k) (ht : represented U t)
    (hpaid : ∀ᶠ m in (U : Filter Nat), k m ≤ G2420.bits (t m)) :
    represented U (fun m => a m ^ k m) := by
  have hp : represented U (fun m => G2420.pref (t m) (k m)) :=
    (toGHull U).prefixRep ht hk
  have hw := represented_powLen_G U ha hp
  apply represented_equiv U hw
  exact hpaid.mono (fun m h => by rw [prefix_paid_length _ _ h])

theorem represented_add (U : Ultrafilter Nat) {a b : Seq}
    (ha : represented U a) (hb : represented U b) :
    represented U (fun m => a m+b m) := by
  let r : Fin 2 → Seq := ![a,b]
  have hr : ∀ j, represented U (r j) := by
    intro j; cases j using Fin.cases
    · exact ha
    · rename_i k; rw [Fin.eq_zero k]; exact hb
  exact formed_rep U .add r hr

theorem represented_mul (U : Ultrafilter Nat) {a b : Seq}
    (ha : represented U a) (hb : represented U b) :
    represented U (fun m => a m*b m) := by
  let r : Fin 2 → Seq := ![a,b]
  have hr : ∀ j, represented U (r j) := by
    intro j; cases j using Fin.cases
    · exact ha
    · rename_i k; rw [Fin.eq_zero k]; exact hb
  exact formed_rep U .mul r hr

theorem represented_min (U : Ultrafilter Nat) {a b : Seq}
    (ha : represented U a) (hb : represented U b) :
    represented U (fun m => min (a m) (b m)) := by
  by_cases h : ∀ᶠ m in (U : Filter Nat), a m ≤ b m
  · exact represented_equiv U ha (h.mono (fun _ h => Nat.min_eq_left h))
  · exact represented_equiv U hb ((Ultrafilter.eventually_not.mpr h).mono
      (fun _ h => Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))))

theorem represented_append (U : Ultrafilter Nat) {b p k w t : Seq}
    (hb : represented U b) (hp : represented U p) (hk : represented U k)
    (hw : represented U w) (ht : represented U t)
    (hpaid : ∀ᶠ m in (U : Filter Nat), k m ≤ G2420.bits (t m)) :
    represented U (fun m => G2420.append (b m) (p m) (k m) (w m)) :=
  represented_add U hp (represented_mul U hw (represented_paid_power U hb hk ht hpaid))

#print axioms bits_div_pow
#print axioms prefix_paid_length
#print axioms represented_paid_power
#print axioms represented_add
#print axioms represented_mul
#print axioms represented_min
#print axioms represented_append
#print axioms paidPower_bound
#print axioms paidPower_exact
#print axioms represented_powLen
#print axioms represented_powLen_G
end
end ATG.AdviceNative2431
