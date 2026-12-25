import PaperIIIPureBitLength

/-! Explicit old-language expansion of the Cook--Nguyen exponent formula,
    author draft §3.3.3, formulae (3.23)--(3.25). All quantifiers are
    bounded numeric quantifiers, not string quantifiers or an exponent term. -/
namespace ATGPaperIIICNExponent
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith
open ATGPaperIIIPureBitLength

def dbl (a : E) : E := add a a
def sq (a : E) : E := mul a a

def divides (a b : E) : P := existsN b fun q=>eq (mul a q) b

def pow2 (x : E) : P := and (lt zero x)
  (all x fun y=>imp (and (lt one y) (divides y x)) (divides (numeral 2) y))

/-- Positive-divisor quotient/remainder relation. Every use below has positive divisor. -/
def qr (x y q r : E) : P := and (eq x (add (mul y q) r)) (lt r y)

def rem (x y r : E) : P := existsN x fun q=>qr x y q r

def pow4 (x : E) : P := and (pow2 x) (rem x (numeral 3) one)

def lenBit (u x : E) : P := or
  (and (eq u zero) (and (eq zero one) (eq zero zero)))
  (existsN x fun q=>existsN u fun r=>and (qr x u q r) (rem q (numeral 2) one))

def sqrtRel (x y : E) : P := and (le (sq y) x) (lt x (sq (succ y)))

def mask (m : E) : P :=
  and (PaperI.NativeFormula.not (lenBit one m))
    (and (lenBit (numeral 2) m)
      (all m fun t=>imp (and (pow2 t) (lt (numeral 2) t))
        (iff (lenBit t m) (and (pow4 t)
          (existsN t fun u=>and (sqrtRel t u) (lenBit u m))))))

def ppow2 (u : E) : P :=
  and (pow2 u) (existsN (dbl u) fun m=>and (lt m (dbl u))
    (and (mask m) (lenBit u m)))

def ext (u z v : E) : P :=
  existsN z fun q=>existsN u fun r=>
    and (qr z u q r) (rem q u v)

def stepRel (u a b : E) : P :=
  existsN u fun a0=>existsN u fun b0=>existsN (sq u) fun a1=>existsN (sq u) fun b1=>
    and (ext u a a0) (and (ext u b b0) (and (ext (sq u) a a1) (and (ext (sq u) b b1)
      (or (and (eq a1 (dbl a0)) (eq b1 (sq b0)))
          (and (eq a1 (succ (dbl a0))) (eq b1 (dbl (sq b0))))))))

def expPositive (x y a b : E) : P :=
  and (lt zero x) (and (lt one y)
    (and (ext (numeral 4) a one) (and (ext (numeral 4) b (numeral 2))
      (and (all y fun u=>imp (and (le (numeral 4) u) (ppow2 u)) (stepRel u a b))
        (existsN (sq y) fun u=>and (ppow2 u) (and (ext u a x) (ext u b y)))))))

def cnExp : Formula :=
  let x:=free 0
  let y:=free 1
  (or (and (eq x zero) (eq y one))
    (existsN (sq (sq y)) fun a=>existsN (sq (sq y)) fun b=>
      and (lt a (sq (sq y))) (and (lt b (sq (sq y))) (expPositive x y a b)))) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem cnExp_scoped : formulaScoped 2 0 cnExp := by
  simp [cnExp,expPositive,stepRel,ext,ppow2,mask,sqrtRel,lenBit,pow4,rem,qr,pow2,divides,
    sq,dbl,formulaScoped,termScoped,all,existsN,free,eq,le,lt,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,imp,iff,
    add,mul,zero,one,succ,numeral,natTerm_scoped]

/-- Meta-level standard interpretations, not symbols added to the old language. -/
def val (n : NEnv listModel) (s : SEnv listModel) (t : NTerm) : Nat := evalTerm listModel n s t

def DvdN (a b : Nat) : Prop := ∃ q≤b,a*q=b
def Pow2N (x : Nat) : Prop := 0<x ∧ ∀ y≤x, (1<y ∧ DvdN y x)→DvdN 2 y
def QRN (x y q r : Nat) : Prop := x=y*q+r ∧ r<y
def RemN (x y r : Nat) : Prop := ∃ q≤x,QRN x y q r
def Pow4N (x : Nat) : Prop := Pow2N x ∧ RemN x 3 1
def LenBitN (u x : Nat) : Prop := ∃ q≤x,∃ r≤u,QRN x u q r ∧ RemN q 2 1
def SqrtN (x y : Nat) : Prop := y*y≤x ∧ x<(y+1)*(y+1)
def MaskN (m : Nat) : Prop := ¬LenBitN 1 m ∧ LenBitN 2 m ∧
  ∀ t≤m,(Pow2N t ∧ 2<t)→(LenBitN t m ↔ Pow4N t ∧ ∃ u≤t,SqrtN t u ∧ LenBitN u m)
def PPow2N (u : Nat) : Prop := Pow2N u ∧ ∃ m≤u+u,m<u+u ∧ MaskN m ∧ LenBitN u m
def ExtN (u z v : Nat) : Prop := ∃ q≤z,∃ r≤u,QRN z u q r ∧ RemN q u v
def StepN (u a b : Nat) : Prop :=
  ∃ a0≤u,∃ b0≤u,∃ a1≤u*u,∃ b1≤u*u,
    ExtN u a a0 ∧ ExtN u b b0 ∧ ExtN (u*u) a a1 ∧ ExtN (u*u) b b1 ∧
      ((a1=a0+a0 ∧ b1=b0*b0) ∨ (a1=a0+a0+1 ∧ b1=b0*b0+b0*b0))
def PositiveN (x y a b : Nat) : Prop :=
  0<x ∧ 1<y ∧ ExtN 4 a 1 ∧ ExtN 4 b 2 ∧
    (∀ u≤y,(4≤u ∧ PPow2N u)→StepN u a b) ∧
    ∃ u≤y*y,PPow2N u ∧ ExtN u a x ∧ ExtN u b y
def ExpN (x y : Nat) : Prop := (x=0 ∧ y=1) ∨
  ∃ a≤(y*y)*(y*y),∃ b≤(y*y)*(y*y),a<(y*y)*(y*y) ∧ b<(y*y)*(y*y) ∧ PositiveN x y a b

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem cnExp_eval (x y : Nat) (s : SEnv listModel) :
    Rel listModel cnExp s x y ↔ ExpN x y := by
  simp [Rel,cnExp,ExpN,expPositive,PositiveN,stepRel,StepN,ext,ExtN,ppow2,PPow2N,
    mask,MaskN,sqrtRel,SqrtN,lenBit,LenBitN,pow4,Pow4N,rem,RemN,qr,QRN,pow2,Pow2N,
    divides,DvdN,sq,dbl,all,existsN,free,eq,le,lt,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,imp,iff,add,mul,zero,one,succ,numeral,Eval,evalTerm,push,pairEnv,
    eval_natTerm_expanded,listModel,Nat.lt_iff_le_and_ne,
    Nat.zero_le,true_and,false_or,not_false_eq_true,
    iff_iff_implies_and_implies]


end ATGPaperIIICNExponent
#print axioms ATGPaperIIICNExponent.cnExp_scoped
#print axioms ATGPaperIIICNExponent.cnExp_eval
