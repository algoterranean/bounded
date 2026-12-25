import PaperIHardStandardBound

/-! Literal heap monotone formula value (Paper I Rev941 §formula value).
The raw layout is 1^a 0 G I, |G|=|I|=a; append the unique physical
word marker. G(0) is padded, internal labels G(v), 1≤v<a.
The represented eval array is an ordinary finite bit set Y of length
at most 2a, with bit zero ignored. Its existence is not asserted here. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def mfvRaw (a : Nat) (G I : Bits) : Bits := List.replicate a true++[false]++G++I

def mfvWord (a : Nat) (G I : Bits) : Bits := mark (mfvRaw a G I)

def mfvG (a : E) (v : E) := add (succ a) v
def mfvI (a : E) (j : E) := add (succ (mul (numeral 2) a)) j

/-- Free number 0=a, string 0=actual marked word. -/
def validAt (a : E) : P :=
  NativeFormula.and (le one a)
    (NativeFormula.and (eq (len 0) (add (mul (numeral 3) a) (numeral 2)))
      (NativeFormula.and (bit (succ (mul (numeral 3) a)) 0)
        (NativeFormula.and (NativeFormula.not (bit a 0))
          (all a fun i=>imp (lt i a) (bit i 0)))))
def validMFVFormula : Formula := (existsN (len 0) validAt) 0

/-- Same actual word, array is string 1; node positions exactly heap
children 2v,2v+1, leaves a+j. -/
def leafEquation (a j : E) : P := NativeFormula.iff (bit (add a j) 1) (bit (mfvI a j) 0)
def gateEquation (a v : E) : P :=
  NativeFormula.iff (bit v 1)
    (NativeFormula.or
      (NativeFormula.and (bit (mfvG a v) 0)
        (NativeFormula.and (bit (mul (numeral 2) v) 1) (bit (succ (mul (numeral 2) v)) 1)))
      (NativeFormula.and (NativeFormula.not (bit (mfvG a v) 0))
        (NativeFormula.or (bit (mul (numeral 2) v) 1) (bit (succ (mul (numeral 2) v)) 1))))

def evalAt (a : E) : P :=
  NativeFormula.and (validAt a)
    (NativeFormula.and (le (len 1) (mul (numeral 2) a))
      (NativeFormula.and (all a fun j=>imp (lt j a) (leafEquation a j))
        (all a fun v=>imp (NativeFormula.and (le one v) (lt v a)) (gateEquation a v))))

def mfvEvalFormula : Formula := (existsN (len 0) evalAt) 0
def mfvPositiveFormula : Formula := .and mfvEvalFormula (.bit .one 1)

def ValidAt (a : Nat) (F : Bits) : Prop :=
  1≤a∧F.length=3*a+2∧bitAt F (3*a+1)∧¬bitAt F a∧∀ i<a,bitAt F i

def HeapEval (a : Nat) (F Y : Bits) : Prop :=
  ValidAt a F∧Y.length≤2*a∧
  (∀ j<a,bitAt Y (a+j)↔bitAt F (2*a+1+j))∧
  (∀ v<a,1≤v→(bitAt Y v↔
      (bitAt F (a+1+v)∧bitAt Y (2*v)∧bitAt Y (2*v+1))∨
      (¬bitAt F (a+1+v)∧(bitAt Y (2*v)∨bitAt Y (2*v+1)))))

theorem validAt_standard (a : Nat) (F Y : Bits) :
    Eval listModel (fun _=>a) (fun i=>if i=0 then F else Y) (validAt (free 0) 0)↔ValidAt a F := by
  simp [validAt,ValidAt,free,NativeFormula.and,le,lt,eq,len,bit,all,imp,NativeFormula.not,
    numeral,one,succ,add,mul,Eval,evalTerm,listModel,push,eval_natTerm_expanded,Nat.lt_iff_le_and_ne,bitAt]

theorem evalAt_standard (a : Nat) (F Y : Bits) :
    Eval listModel (fun _=>a) (fun i=>if i=0 then F else Y) (evalAt (free 0) 0)↔HeapEval a F Y := by
  unfold evalAt HeapEval
  simp only [NativeFormula.and,Eval]
  rw [validAt_standard]
  apply and_congr Iff.rfl
  simp [leafEquation,gateEquation,mfvG,mfvI,NativeFormula.iff,NativeFormula.and,NativeFormula.or,NativeFormula.not,
    free,le,lt,eq,len,bit,all,imp,numeral,one,succ,add,mul,Eval,evalTerm,listModel,push,
    eval_natTerm_expanded,Nat.lt_iff_le_and_ne,bitAt,iff_def,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  constructor
  · intro hl hLeaf hGate
    refine ⟨hl,hLeaf,?_⟩
    intro v hv hne h1
    exact hGate v hv h1 hv hne
  · intro hl hLeaf hGate
    refine ⟨hl,hLeaf,?_⟩
    intro v hv h1 hv' hne
    exact hGate v hv hne h1

theorem mfvEval_standard (F Y : Bits) (ν : NEnv listModel) :
    Eval listModel ν (fun i=>if i=0 then F else Y) mfvEvalFormula ↔ ∃ a,HeapEval a F Y := by
  unfold mfvEvalFormula
  change (∃ a≤F.length,Eval listModel (push a ν) (fun i=>if i=0 then F else Y) (evalAt (free 0) 0))↔_
  -- the body uses only the one free numerical variable
  have he (a : Nat) : Eval listModel (push a ν) (fun i=>if i=0 then F else Y) (evalAt (free 0) 0)↔HeapEval a F Y := by
    have heq : Eval listModel (push a ν) (fun i=>if i=0 then F else Y) (evalAt (free 0) 0)↔
       Eval listModel (fun _=>a) (fun i=>if i=0 then F else Y) (evalAt (free 0) 0) := by
      unfold evalAt validAt leafEquation gateEquation mfvG mfvI
      rfl
    exact heq.trans (evalAt_standard a F Y)
  simp_rw [he]
  constructor
  · rintro ⟨a,_,ha⟩;exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,by have := ha.1.2.1;omega,ha⟩

#print axioms validAt_standard
#print axioms evalAt_standard
#print axioms mfvEval_standard
end
end PaperI.MFV
