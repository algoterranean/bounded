namespace R2121
open ATG.BinaryPVFormation

abbrev Word := List Bool
def wordNum : Word → Nat
  | [] => 0
  | b::w => (if b then 1 else 0)+2*wordNum w

def numWord (n : Nat) : Word := (List.range n.size).map (Nat.testBit n)

theorem numBound (w : Word) : wordNum w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons,Nat.pow_succ]
    cases b <;> simp [wordNum] <;> omega

theorem markedLower (w : Word) : 2^w.length ≤ wordNum (w++[true]) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons,Nat.pow_succ]
    cases b <;> simp [wordNum] <;> omega

theorem markedSize (w : Word) : (wordNum (w++[true])).size=w.length+1 := by
  have hl := markedLower w
  have hu := numBound (w++[true])
  simp only [List.length_append,List.length_singleton] at hu
  have hp : 0 < 2^w.length := Nat.pow_pos (by decide)
  have hn : wordNum (w++[true]) ≠ 0 := by omega
  unfold Nat.size
  rw [if_neg hn]
  rw [(Nat.log2_eq_iff hn).mpr ⟨hl,hu⟩]

theorem bitExact (w : Word) (i : Nat) (hi : i<w.length) :
    (wordNum w).testBit i=w[i] := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero => cases b <;> simp [wordNum,Nat.testBit_zero] <;> omega
    | succ i =>
      rw [Nat.testBit_succ]
      have hd : wordNum (b::w)/2=wordNum w := by cases b <;> simp [wordNum] <;> omega
      rw [hd]
      exact ih i (by simpa using hi)

theorem numericMarkedRoundtrip (w : Word) : numWord (wordNum (w++[true]))=w++[true] := by
  apply List.ext_getElem
  · simp [numWord,markedSize]
  · intro i h₁ h₂
    simp [numWord,bitExact _ _ h₂]

theorem wordNumAppend (a b : Word) : wordNum (a++b)=wordNum a+2^a.length*wordNum b := by
  induction a with
  | nil => simp [wordNum]
  | cons c a ih =>
    simp only [List.cons_append,wordNum,List.length_cons,Nat.pow_succ,ih]
    have hm : (2^a.length*2)*wordNum b=2*(2^a.length*wordNum b) := by
      simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    rw [hm]
    omega

theorem numericDrop (a b : Word) :
    (wordNum (a++b)) >>> a.length=wordNum b := by
  rw [Nat.shiftRight_eq_div_pow,wordNumAppend,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (numBound a),Nat.zero_add]

-- Actual G2012 outer.py frame and packet layout, one terminal marker.
def frame (w : Word) : Word := List.replicate w.length true ++ [false] ++ w
def packet (t : Word) (yes : Bool) (tr clock a : Word) : Word :=
  frame t ++ frame [yes] ++ frame tr ++ frame clock ++ frame a ++ [true]

def C0 {n : Nat} : Term n := .app .zero Fin.elim0
def C1 {n : Nat} : Term n := .app .succ (fun _=>C0)
def C2 {n : Nat} : Term n := .app .succ (fun _=>C1)
def unary {n : Nat} (c : Code 1) (x : Term n) : Term n := .app c (fun _=>x)
def binary {n : Nat} (c : Code 2) (x y : Term n) : Term n := .app c (Fin.cases x (fun _=>y))
def addT {n : Nat} := @binary n .add
def mulT {n : Nat} := @binary n .mul
def mspT {n : Nat} := @binary n .msp
def succT {n : Nat} := @unary n .succ
def lenT {n : Nat} := @unary n .len

def trailCode : Code 1 :=
  .notation .zero (.compose C0) (.compose (succT (.var 0))) (.compose (lenT (.var 0)))
def parityCode : Code 1 :=
  .notation .zero (.compose C0) (.compose C1) (.compose C1)
def nonzeroCode : Code 1 :=
  .notation .zero (.compose C1) (.compose C1) (.compose C1)
def stripHighCode : Code 1 :=
  .notation .zero (.compose (mulT C2 (.var 0)))
    (.compose (addT (mulT C2 (.var 0)) (unary nonzeroCode (.var 1))))
    (.compose (.var 0))

def ev1 (c : Code 1) (n : Nat) : Nat := evalCode c (fun _=>n)

theorem evNotationOne (g : Code 0) (h0 h1 : Code 2) (b : Code 1) (n : Nat) :
    ev1 (.notation g h0 h1 b) n =
    recValue (evalCode g) (evalCode h0) (evalCode h1) (evalCode b) (fun j=>Fin.elim0 j) n := by
  change recValue _ _ _ _ (tail (fun _=>n)) n=_
  congr 1
  funext j
  exact Fin.elim0 j

theorem trailBound (n : Nat) : ev1 trailCode n≤n.size := by
  rw [trailCode,evNotationOne]
  exact recValue_bound (evalCode (.zero : Code 0))
    (evalCode (.compose (C0 : Term 2))) (evalCode (.compose (succT (.var 0 : Term 2))))
    (evalCode (.compose (lenT (.var 0 : Term 1)))) (fun j=>Fin.elim0 j) n

theorem trailEven (u : Nat) : ev1 trailCode (2*u)=0 := by
  rw [trailCode,evNotationOne,recValue]
  split
  · simp [capValue,evalCode,evalTerm,C0]
  · simp [show 2*u%2=0 by omega,capValue,evalCode,evalTerm,C0]

theorem trailOddMarked (w : Word) :
    ev1 trailCode (2*wordNum (w++[true])+1)=ev1 trailCode (wordNum (w++[true]))+1 := by
  let u:=wordNum (w++[true])
  have hs : (2*u+1).size=u.size+1 := by
    have h₁:=markedSize (true::w)
    have h₂:=markedSize w
    change (1+2*u).size=(w.length+1)+1 at h₁
    change u.size=w.length+1 at h₂
    rw [show 2*u+1=1+2*u by omega,h₁,h₂]
  have hb : ev1 trailCode u+1≤(2*u+1).size := by rw [hs]; have := trailBound u; omega
  change ev1 trailCode (2*u+1)=ev1 trailCode u+1
  rw [trailCode,evNotationOne,recValue,dif_neg (by omega)]
  simp only [show (2*u+1)/2=u by omega,show (2*u+1)%2=1 by omega,if_neg (Nat.one_ne_zero)]
  rw [←evNotationOne]
  change capValue (ev1 trailCode u+1) (2*u+1).size=_
  exact capValue_eq hb

theorem trailFrame (a b : Word) :
    ev1 trailCode (wordNum (frame a++b++[true]))=a.length := by
  have h : ∀ n r, ev1 trailCode (wordNum ((List.replicate n true++false::r)++[true]))=n := by
    intro n
    induction n with
    | zero =>
      intro r
      simpa [wordNum] using trailEven (wordNum (r++[true]))
    | succ n ih =>
      intro r
      change ev1 trailCode (wordNum (true::((List.replicate n true++false::r)++[true])))=n+1
      change ev1 trailCode (1+2*wordNum ((List.replicate n true++false::r)++[true]))=n+1
      rw [show 1+2*wordNum ((List.replicate n true++false::r)++[true])=
          2*wordNum ((List.replicate n true++false::r)++[true])+1 by omega,trailOddMarked]
      rw [ih r]
  simpa [frame,List.append_assoc] using h a.length (a++b)

def skipCode : Code 1 := .compose (mspT (.var 0)
  (succT (mulT C2 (unary trailCode (.var 0)))))
def signCode : Code 1 := .compose (unary parityCode
  (mspT (unary skipCode (.var 0)) C2))
def skip4T : Term 1 := unary skipCode (unary skipCode (unary skipCode (unary skipCode (.var 0))))
def assignmentCode : Code 1 := .compose (unary stripHighCode
  (mspT skip4T (succT (unary trailCode skip4T))))

theorem skipFrame (a b : Word) :
   ev1 skipCode (wordNum (frame a++b++[true]))=wordNum (b++[true]) := by
  change (wordNum (frame a++b++[true])) >>> (2*ev1 trailCode (wordNum (frame a++b++[true]))+1)=_
  rw [trailFrame]
  have hl : (frame a).length=2*a.length+1 := by simp [frame]; omega
  rw [←hl,List.append_assoc,numericDrop]

theorem parityExact (n : Nat) : ev1 parityCode n=n%2 := by
  rw [parityCode,evNotationOne,recValue]
  split
  · rename_i h; subst n; rfl
  · by_cases h:n%2=0
    · simp [h,capValue,evalCode,evalTerm,C0,C1]
    · have ho:n%2=1:=by omega
      simp [h,ho,capValue,evalCode,evalTerm,C0,C1]

theorem nonzeroExact (n : Nat) : ev1 nonzeroCode n=(if n=0 then 0 else 1) := by
  rw [nonzeroCode,evNotationOne,recValue]
  split
  · rename_i h; subst n; rfl
  · rename_i h
    by_cases h0:n%2=0 <;> simp [h,h0,capValue,evalCode,evalTerm,C1,C0]

theorem stripOne : ev1 stripHighCode 1=0 := by
  rw [stripHighCode,evNotationOne,recValue,dif_neg (by decide)]
  simp only [show 1/2=0 by decide,show 1%2=1 by decide,if_neg (Nat.one_ne_zero)]
  rw [recValue,dif_pos rfl]
  change capValue (2*capValue 0 0 + ev1 nonzeroCode 0) 1=0
  rw [nonzeroExact]
  rfl

theorem stripMarked (w : Word) : ev1 stripHighCode (wordNum (w++[true]))=wordNum w := by
  induction w with
  | nil => exact stripOne
  | cons b w ih =>
    let u:=wordNum (w++[true])
    have hu : u≠0 := by have := markedLower w; have hh : 0<2^w.length:=Nat.pow_pos (by decide); omega
    have hw : wordNum w≤u := by rw [show u=wordNum (w++[true]) by rfl,wordNumAppend]; simp [wordNum]
    change ev1 stripHighCode u=wordNum w at ih
    cases b
    · simp only [List.cons_append,wordNum,Bool.false_eq_true,if_false,Nat.zero_add]
      change ev1 stripHighCode (2*u)=2*wordNum w
      rw [stripHighCode,evNotationOne,recValue,dif_neg (by omega)]
      simp only [show 2*u/2=u by omega,show 2*u%2=0 by omega,if_true]
      rw [←evNotationOne]
      change capValue (2*ev1 stripHighCode u) (2*u)=_
      rw [ih,capValue_eq (by omega)]
    · simp only [List.cons_append,wordNum,if_true]
      change ev1 stripHighCode (1+2*u)=1+2*wordNum w
      rw [show 1+2*u=2*u+1 by omega,stripHighCode,evNotationOne,recValue,dif_neg (by omega)]
      simp only [show (2*u+1)/2=u by omega,show (2*u+1)%2=1 by omega,if_neg (Nat.one_ne_zero)]
      rw [←evNotationOne]
      change capValue (2*ev1 stripHighCode u+ev1 nonzeroCode u) (2*u+1)=_
      rw [ih,nonzeroExact,if_neg hu,capValue_eq (by omega)]
      omega

theorem signProjection (t tr clock a : Word) (yes : Bool) :
    ev1 signCode (wordNum (packet t yes tr clock a))=(if yes then 1 else 0) := by
  unfold packet
  change ev1 parityCode ((ev1 skipCode (wordNum (frame t++frame [yes]++frame tr++frame clock++frame a++[true]))) >>> 2)=_
  rw [show frame t++frame [yes]++frame tr++frame clock++frame a++[true]=
      frame t++(frame [yes]++frame tr++frame clock++frame a)++[true] by simp [List.append_assoc],
      skipFrame]
  rw [show (frame [yes]++frame tr++frame clock++frame a++[true])=
      [true,false]++(yes::(frame tr++frame clock++frame a++[true])) by simp [frame,List.append_assoc],
      show (2:Nat)=[true,false].length by decide,numericDrop,parityExact]
  cases yes <;> simp [wordNum] <;> omega

theorem assignmentProjection (t tr clock a : Word) (yes : Bool) :
    ev1 assignmentCode (wordNum (packet t yes tr clock a))=wordNum a := by
  let z:=wordNum (packet t yes tr clock a)
  change ev1 stripHighCode ((ev1 skipCode (ev1 skipCode (ev1 skipCode (ev1 skipCode z)))) >>>
    (ev1 trailCode (ev1 skipCode (ev1 skipCode (ev1 skipCode (ev1 skipCode z))))+1))=_
  have h4 : ev1 skipCode (ev1 skipCode (ev1 skipCode (ev1 skipCode z)))=
    wordNum (frame a++[true]) := by
      unfold z packet
      simp only [List.append_assoc]
      have sk : ∀ x y, ev1 skipCode (wordNum (frame x++(y++[true])))=wordNum (y++[true]) := by
        intro x y; simpa [List.append_assoc] using skipFrame x y
      rw [show frame t ++ (frame [yes] ++ (frame tr ++ (frame clock ++ (frame a ++ [true])))) =
          frame t ++ ((frame [yes]++frame tr++frame clock++frame a)++[true]) by simp [List.append_assoc],sk]
      rw [show (frame [yes]++frame tr++frame clock++frame a)++[true]=
          frame [yes]++((frame tr++frame clock++frame a)++[true]) by simp [List.append_assoc],sk]
      rw [show (frame tr++frame clock++frame a)++[true]=
          frame tr++((frame clock++frame a)++[true]) by simp [List.append_assoc],sk]
      rw [show (frame clock++frame a)++[true]=frame clock++(frame a++[true]) by simp [List.append_assoc],sk]
  rw [h4,show frame a++[true]=frame a++[]++[true] by simp,trailFrame]
  rw [show frame a++[]++[true]=(List.replicate a.length true++[false])++(a++[true]) by simp [frame,List.append_assoc]]
  have hh : (List.replicate a.length true++[false]).length=a.length+1 := by simp
  rw [←hh,numericDrop,stripMarked]

#print axioms numericMarkedRoundtrip
#print axioms numericDrop
#print axioms trailFrame
#print axioms skipFrame
#print axioms stripMarked
#print axioms signProjection
#print axioms assignmentProjection
end R2121

namespace R2121
open ATG.BinaryPVFormation

theorem numericRoundtrip (n : Nat) : wordNum (numWord n)=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hl : (numWord n).length=n.size := by simp [numWord]
  by_cases hi : i<n.size
  · have hh : i<(numWord n).length := hl ▸ hi
    rw [bitExact _ _ hh]
    simp [numWord]
  · have hsize : n<2^n.size := by
      by_cases hz : n=0
      · subst n; decide
      · unfold Nat.size
        rw [if_neg hz]
        exact (Nat.log2_lt hz).mp (by omega)
    have hle : n.size≤i := by omega
    have hp := Nat.pow_le_pow_right (by decide : 2>0) hle
    have hw := numBound (numWord n)
    rw [hl] at hw
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsize hp)]

theorem publicFieldIndependence (t tr c t' tr' c' a : Word) (yes : Bool) :
    ev1 signCode (wordNum (packet t yes tr c a))=ev1 signCode (wordNum (packet t' yes tr' c' a)) ∧
    ev1 assignmentCode (wordNum (packet t yes tr c a))=
      ev1 assignmentCode (wordNum (packet t' yes tr' c' a)) := by
  constructor
  · rw [signProjection,signProjection]
  · rw [assignmentProjection,assignmentProjection]

theorem skipZero : ev1 skipCode 0=0 := by
  change 0 >>> (2*ev1 trailCode 0+1)=0
  exact Nat.zero_shiftRight _

theorem guardSign : ev1 signCode 0=0 := by
  change ev1 parityCode ((ev1 skipCode 0) >>> 2)=0
  rw [skipZero,Nat.zero_shiftRight,parityExact]

theorem stripZero : ev1 stripHighCode 0=0 := by
  rw [stripHighCode,evNotationOne,recValue,dif_pos rfl]
  rfl

theorem guardAssignment : ev1 assignmentCode 0=0 := by
  change ev1 stripHighCode ((ev1 skipCode (ev1 skipCode (ev1 skipCode (ev1 skipCode 0)))) >>>
    (ev1 trailCode (ev1 skipCode (ev1 skipCode (ev1 skipCode (ev1 skipCode 0))))+1))=0
  simp only [skipZero,Nat.zero_shiftRight,stripZero]

#print axioms numericRoundtrip
#print axioms publicFieldIndependence
#print axioms guardSign
#print axioms guardAssignment
end R2121
