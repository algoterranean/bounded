import BinaryPVBisectionWitness1071
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVBisectionWitness1071
noncomputable section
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


def divTerm {n} (a b : Term n) : Term n :=
 chooseT b (.app (witness divTest) ![succ a,a,b]) z

def subTerm {n} (a b : Term n) : Term n :=
 chooseT (leT b a) (.app (witness subTest) ![succ a,a,b]) z

def modTerm {n} (a b : Term n) : Term n :=
 subTerm a (mul (divTerm a b) b)

theorem divTerm_exact {n} (a b : Term n) (x : Args n) :
 evalTerm (divTerm a b) x = evalTerm a x / evalTerm b x := by
 unfold divTerm chooseT
 change evalCode chooseCode (fun j=>evalTerm (![b,.app (witness divTest) ![succ a,a,b],z] j) x)=_
 rw [eval_vec3,choose_exact]
 change (if evalTerm b x=0 then 0 else
    evalCode (witness divTest) (fun j=>evalTerm (![succ a,a,b] j) x))=_
 rw [eval_vec3]
 by_cases h:evalTerm b x=0
 · simp [h]
 · rw [if_neg h]
   change evalCode (witness divTest) (push (evalTerm a x+1) ![evalTerm a x,evalTerm b x])=_
   exact div_witness_exact _ _ (Nat.pos_of_ne_zero h)

theorem subTerm_exact {n} (a b : Term n) (x : Args n) :
 evalTerm (subTerm a b) x = evalTerm a x - evalTerm b x := by
 unfold subTerm chooseT
 change evalCode chooseCode (fun j=>evalTerm (![leT b a,.app (witness subTest) ![succ a,a,b],z] j) x)=_
 rw [eval_vec3,choose_exact]
 change (if evalCode leCode (fun j=>evalTerm (![b,a] j) x)=0 then 0 else
    evalCode (witness subTest) (fun j=>evalTerm (![succ a,a,b] j) x))=_
 rw [eval_vec2,le_exact,eval_vec3]
 by_cases h:evalTerm b x≤evalTerm a x
 · simp only [h,if_true,one_ne_zero,if_false]
   change evalCode (witness subTest) (push (evalTerm a x+1) ![evalTerm a x,evalTerm b x])=_
   exact sub_witness_exact _ _ h
 · simp [h,Nat.sub_eq_zero_of_le (by omega : evalTerm a x≤evalTerm b x)]

theorem modTerm_exact {n} (a b : Term n) (x : Args n) :
 evalTerm (modTerm a b) x = evalTerm a x % evalTerm b x := by
 rw [modTerm,subTerm_exact]
 change evalTerm a x-evalTerm (divTerm a b) x*evalTerm b x=_
 rw [divTerm_exact,Nat.mod_eq_sub_mul_div,Nat.mul_comm]

def minTerm {n} (a b : Term n) : Term n:=chooseT (leT a b) a b

#print axioms divTerm_exact
#print axioms subTerm_exact
#print axioms modTerm_exact
end
end G3510
