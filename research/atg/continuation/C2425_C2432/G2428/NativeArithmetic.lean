import FullAdapter
import NativeBisectionCode2428
namespace G2428
open ATG.AdviceNative2431 ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVIteration
open ATG.NativeBisectionCode2428
noncomputable section

theorem rep2 (U : Ultrafilter Nat) (c : Code 2) {a b : Nat→Nat}
 (ha : represented U a) (hb : represented U b) :
 represented U (fun m=>evalCode c ![a m,b m]) := by
 have h := formed_rep U c ![a,b] (by
   intro j; cases j using Fin.cases
   · exact ha
   · rename_i l; rw [Fin.eq_zero l];exact hb)
 convert h using 2
 congr 1
 funext j
 cases j using Fin.cases
 · rfl
 · rename_i l; rw [Fin.eq_zero l];rfl

theorem rep3 (U : Ultrafilter Nat) (c : Code 3) {a b d : Nat→Nat}
 (ha : represented U a) (hb : represented U b) (hd : represented U d) :
 represented U (fun m=>evalCode c ![a m,b m,d m]) := by
 have h := formed_rep U c ![a,b,d] (by
   intro j; cases j using Fin.cases
   · exact ha
   · rename_i l; cases l using Fin.cases
     · exact hb
     · rename_i k; rw [Fin.eq_zero k];exact hd)
 convert h using 2
 congr 1
 funext j
 cases j using Fin.cases
 · rfl
 · rename_i l; cases l using Fin.cases
   · rfl
   · rename_i k; rw [Fin.eq_zero k];rfl

theorem represented_choose (U : Ultrafilter Nat) {s a b : Nat→Nat}
 (hs : represented U s) (ha : represented U a) (hb : represented U b) :
 represented U (fun m=>if s m=0 then b m else a m) := by
 simpa only [choose_exact] using rep3 U chooseCode hs ha hb

theorem represented_le (U : Ultrafilter Nat) {a b : Nat→Nat}
 (ha : represented U a) (hb : represented U b) :
 represented U (fun m=>if a m≤b m then 1 else 0) := by
 simpa only [le_exact] using rep2 U leCode ha hb

theorem represented_min (U : Ultrafilter Nat) {a b : Nat→Nat}
 (ha : represented U a) (hb : represented U b) : represented U (fun m=>min (a m) (b m)) := by
 have h := represented_choose U (represented_le U ha hb) ha hb
 convert h using 1
 funext m
 by_cases he:a m≤b m
 · simp [he]
 · simp [he,Nat.min_eq_right (by omega : b m≤a m)]

-- Inputs p(candidate, numerator, denominator). Bound numerator+1.
def divTest : Code 3 := .compose (leT (mul (.var 0) (.var 2)) (.var 1))
def subTest : Code 3 := .compose (leT (add (.var 0) (.var 2)) (.var 1))

theorem divTest_exact (w a b : Nat) :
 evalCode divTest (push w ![a,b])=(if w*b≤a then 1 else 0) := by
 change evalCode leCode (fun j=>evalTerm (![mul (.var 0) (.var 2),.var 1] j) (push w ![a,b]))=_
 rw [eval_vec2,le_exact]
 rfl

theorem subTest_exact (w a b : Nat) :
 evalCode subTest (push w ![a,b])=(if w+b≤a then 1 else 0) := by
 change evalCode leCode (fun j=>evalTerm (![add (.var 0) (.var 2),.var 1] j) (push w ![a,b]))=_
 rw [eval_vec2,le_exact]
 rfl

theorem div_witness_exact (a b : Nat) (hb : 0<b) :
 evalCode (witness divTest) (push (a+1) ![a,b])=a/b := by
 have h1 : evalCode divTest (push 0 ![a,b])≠0 := by simp [divTest_exact]
 have h2 : evalCode divTest (push (a+1) ![a,b])=0 := by
   rw [divTest_exact,if_neg]
   exact fun h=>by
     have := Nat.mul_le_mul_left (a+1) hb
     omega
 have h := witness_spec divTest (a+1) ![a,b] h1 h2
 dsimp only at h
 let w:=evalCode (witness divTest) (push (a+1) ![a,b])
 have hle : w*b≤a := by
   rw [divTest_exact] at h
   by_contra hnot
   simp [w,hnot] at *
 have hgt : a<(w+1)*b := by
   have h3:=h.2.2
   rw [divTest_exact] at h3
   by_contra! hn
   have hf : (if (w+1)*b≤a then 1 else 0)=0 := h3
   simp [hn] at hf
 exact Nat.le_antisymm ((Nat.le_div_iff_mul_le hb).mpr hle)
   (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr hgt))

theorem sub_witness_exact (a b : Nat) (hb : b≤a) :
 evalCode (witness subTest) (push (a+1) ![a,b])=a-b := by
 have h1 : evalCode subTest (push 0 ![a,b])≠0 := by simp [subTest_exact,hb]
 have h2 : evalCode subTest (push (a+1) ![a,b])=0 := by rw [subTest_exact,if_neg]; omega
 have h:=witness_spec subTest (a+1) ![a,b] h1 h2
 dsimp only at h
 let w:=evalCode (witness subTest) (push (a+1) ![a,b])
 have h1' : w+b≤a := by
   have e := h.2.1; rw [subTest_exact] at e
   by_contra hn
   have hf : (if w+b≤a then 1 else 0)≠0 := e
   simp [hn] at hf
 have h2' : a<w+1+b := by
   have e := h.2.2; rw [subTest_exact] at e
   by_contra! hn
   have hf : (if w+1+b≤a then 1 else 0)=0 := e
   simp [hn] at hf
 omega

theorem represented_div (U : Ultrafilter Nat) {a b : Nat→Nat} (ha : represented U a) (hb : represented U b) :
 represented U (fun m=>a m/b m) := by
 have hz : represented U (fun _=>0) := core_represented U (.advice _ (PolyMag.constant 0))
 have hs := (fullG U).succ ha
 have hw := rep3 U (witness divTest) hs ha hb
 have hh := represented_choose U hb hw hz
 convert hh using 1
 funext m
 by_cases he:b m=0
 · simp [he]
 · simp only [if_neg he]
   exact (div_witness_exact _ _ (by omega)).symm

theorem represented_sub (U : Ultrafilter Nat) {a b : Nat→Nat} (ha : represented U a) (hb : represented U b) :
 represented U (fun m=>a m-b m) := by
 have hz : represented U (fun _=>0) := core_represented U (.advice _ (PolyMag.constant 0))
 have hs := (fullG U).succ ha
 have hw := rep3 U (witness subTest) hs ha hb
 have hh := represented_choose U (represented_le U hb ha) hw hz
 convert hh using 1
 funext m
 by_cases he:b m≤a m
 · simp only [he,if_true,one_ne_zero,if_false]
   exact (sub_witness_exact _ _ he).symm
 · simp [he,Nat.sub_eq_zero_of_le (by omega : a m≤b m)]

theorem represented_mod (U : Ultrafilter Nat) {a b : Nat→Nat} (ha : represented U a) (hb : represented U b) :
 represented U (fun m=>a m%b m) := by
 have h := represented_sub U ha (rep2 U .mul (represented_div U ha hb) hb)
 convert h using 1
 funext m
 change a m % b m = a m - (a m / b m * b m)
 exact Nat.mod_eq_sub_mul_div.trans (by rw [Nat.mul_comm])

#print axioms represented_min
#print axioms represented_div
#print axioms represented_sub
#print axioms represented_mod
end
end G2428
