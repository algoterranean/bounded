import KeyHull
import FullArithOps

namespace ATG.KeyedNative2615
open ATG.AdviceNative2431 ATG.BinaryPVFormation ATG.BinaryPVFOL
open ATG.BinaryPVBaseAxioms ATG.BinaryPVBoundedInduction
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVIteration
open ATG.SevenNativeTheory2423 ATG.NativeBisectionCode2428 G2428 Filter
noncomputable section
set_option maxHeartbeats 2000000

variable {key : Seq} {U : Ultrafilter Nat}

theorem rep2 (c : Code 2) {a b : Seq}
    (ha : Rep key U a) (hb : Rep key U b) :
    Rep key U (fun m => evalCode c ![a m,b m]) := by
  classical
  have h := rep_formed key U c ![a,b] (by
    intro j; cases j using Fin.cases
    · exact ha
    · rename_i l; rw [Fin.eq_zero l]; exact hb)
  convert h using 2
  congr 1
  funext j
  cases j using Fin.cases
  · rfl
  · rename_i l; rw [Fin.eq_zero l]; rfl

theorem rep3 (c : Code 3) {a b d : Seq}
    (ha : Rep key U a) (hb : Rep key U b) (hd : Rep key U d) :
    Rep key U (fun m => evalCode c ![a m,b m,d m]) := by
  classical
  have h := rep_formed key U c ![a,b,d] (by
    intro j; cases j using Fin.cases
    · exact ha
    · rename_i l; cases l using Fin.cases
      · exact hb
      · rename_i k; rw [Fin.eq_zero k]; exact hd)
  convert h using 2
  congr 1
  funext j
  cases j using Fin.cases
  · rfl
  · rename_i l; cases l using Fin.cases
    · rfl
    · rename_i k; rw [Fin.eq_zero k];rfl

theorem rep_choose {s a b : Seq} (hs : Rep key U s) (ha : Rep key U a) (hb : Rep key U b) :
    Rep key U (fun m=>if s m=0 then b m else a m) := by
  simpa only [choose_exact] using rep3 chooseCode hs ha hb

theorem rep_le {a b : Seq} (ha : Rep key U a) (hb : Rep key U b) :
    Rep key U (fun m=>if a m≤b m then 1 else 0) := by
  simpa only [le_exact] using rep2 leCode ha hb

theorem rep_add {a b : Seq} (ha : Rep key U a) (hb : Rep key U b) :
    Rep key U (fun m => a m+b m) := rep2 .add ha hb

theorem rep_mul {a b : Seq} (ha : Rep key U a) (hb : Rep key U b) :
    Rep key U (fun m => a m*b m) := rep2 .mul ha hb

theorem rep_min {a b : Seq} (ha : Rep key U a) (hb : Rep key U b) :
    Rep key U (fun m=>min (a m) (b m)) := by
  by_cases h : ∀ᶠ m in (U : Filter Nat), a m ≤ b m
  · exact rep_equiv ha (h.mono (fun _ h => Nat.min_eq_left h))
  · exact rep_equiv hb ((Ultrafilter.eventually_not.mpr h).mono
      (fun _ h => Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))))

theorem rep_div (hk : PolySize key) {a b : Seq}
    (ha : Rep key U a) (hb : Rep key U b) :
    Rep key U (fun m=>a m/b m) := by
  have hz := rep_const key U 0
  have hs := (keyedG key U hk).succ ha
  have hw := rep3 (witness divTest) hs ha hb
  have hh := rep_choose hb hw hz
  convert hh using 1
  funext m
  by_cases he:b m=0
  · simp [he]
  · simp only [if_neg he]
    exact (div_witness_exact _ _ (by omega)).symm

theorem rep_sub (hk : PolySize key) {a b : Seq}
    (ha : Rep key U a) (hb : Rep key U b) :
    Rep key U (fun m=>a m-b m) := by
  have hz := rep_const key U 0
  have hs := (keyedG key U hk).succ ha
  have hw := rep3 (witness subTest) hs ha hb
  have hh := rep_choose (rep_le hb ha) hw hz
  convert hh using 1
  funext m
  by_cases he:b m≤a m
  · simp only [he,if_true,one_ne_zero,if_false]
    exact (sub_witness_exact _ _ he).symm
  · simp [he,Nat.sub_eq_zero_of_le (by omega : a m≤b m)]

theorem rep_mod (hk : PolySize key) {a b : Seq}
    (ha : Rep key U a) (hb : Rep key U b) :
    Rep key U (fun m=>a m%b m) := by
  have h := rep_sub hk ha (rep_mul (rep_div hk ha hb) hb)
  convert h using 1
  funext m
  change a m % b m = a m - (a m / b m * b m)
  exact Nat.mod_eq_sub_mul_div.trans (by rw [Nat.mul_comm])

theorem rep_powLen {a t : Seq} (ha : Rep key U a) (ht : Rep key U t) :
    Rep key U (fun m => a m ^ G2420.bits (t m)) := by
  have h := rep2 paidPower ht ha
  apply rep_equiv h
  apply Filter.Eventually.of_forall
  intro m
  rw [←size_bits, ←paidPower_exact (t m) (a m)]
  congr 1
  funext j
  cases j using Fin.cases
  · rfl
  · rename_i l; rw [Fin.eq_zero l];rfl

theorem rep_paid_power (hk : PolySize key) {a k t : Seq}
    (ha : Rep key U a) (hK : Rep key U k) (ht : Rep key U t)
    (hpaid : ∀ᶠ m in (U : Filter Nat), k m ≤ G2420.bits (t m)) :
    Rep key U (fun m => a m ^ k m) := by
  have hp : Rep key U (fun m => G2420.pref (t m) (k m)) :=
    (keyedG key U hk).prefixRep ht hK
  have hw := rep_powLen ha hp
  apply rep_equiv hw
  exact hpaid.mono (fun m h => by rw [prefix_paid_length _ _ h])

theorem rep_append (hk : PolySize key) {b p k w t : Seq}
    (hb : Rep key U b) (hp : Rep key U p) (hK : Rep key U k)
    (hw : Rep key U w) (ht : Rep key U t)
    (hpaid : ∀ᶠ m in (U : Filter Nat), k m ≤ G2420.bits (t m)) :
    Rep key U (fun m => G2420.append (b m) (p m) (k m) (w m)) :=
  rep_add hp (rep_mul hw (rep_paid_power hk hb hK ht hpaid))

def keyedArith (key : Seq) (U : Ultrafilter Nat) (hk : PolySize key) :
    G2420.ArithOps (keyedG key U hk) where
  minRep := rep_min
  appendRep := rep_append hk
  digitRep := fun hb hp hK ht hpaid =>
    rep_mod hk (rep_div hk hp (rep_paid_power hk hb hK ht hpaid)) hb
  add := rep_add
  mul := rep_mul
  sub := rep_sub hk
  div := rep_div hk
  mod := rep_mod hk
  powLen := rep_powLen

#print axioms rep_div
#print axioms rep_sub
#print axioms rep_mod
#print axioms rep_paid_power
#print axioms keyedArith

end
end ATG.KeyedNative2615
