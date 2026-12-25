import BinaryPVComprehensionExact

/-! Formed binary conditional, Boolean operations, and exact
comparison primitives; condition uses literal nonzero value. -/
namespace ATG.BinaryPVSelect
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVNamedPower ATG.BinaryPVCut
noncomputable section
set_option maxHeartbeats 1000000

def chooseCode:Code 3:=
  .notation (.compose (.var 1)) (.compose (.var 2)) (.compose (.var 2))
    (.compose (add (.var 1) (.var 2)))
def chooseT {n:Nat}(s a b:Term n):Term n:=.app chooseCode ![s,a,b]

theorem choose_exact (s a b:Nat):evalCode chooseCode ![s,a,b]=if s=0 then b else a:=by
  unfold chooseCode
  rw [evalCode,recValue]
  by_cases h:s=0
  · rw [dif_pos (show (![s,a,b]:Args 3) 0=0 from h)]
    change capValue b (a+b)=_
    rw [capValue_eq (Nat.le_add_left b a),if_pos h]
  · rw [dif_neg (show (![s,a,b]:Args 3) 0≠0 from h)]
    simp only [ite_self]
    change capValue a (a+b)=_
    rw [capValue_eq (Nat.le_add_right a b),if_neg h]

def orT {n:Nat}(a b:Term n):Term n:=nzT (add a b)
def andT {n:Nat}(a b:Term n):Term n:=mul a b
def impT {n:Nat}(a b:Term n):Term n:=orT (notT a) b
def eqBitT {n:Nat}(a b:Term n):Term n:=add (mul a b) (mul (notT a) (notT b))

theorem eqBit_exact {n:Nat}(a b:Term n)(x:Args n)
    (ha:evalTerm a x≤1)(hb:evalTerm b x≤1):
    evalTerm (eqBitT a b) x=if evalTerm a x=evalTerm b x then 1 else 0:=by
  change evalTerm a x*evalTerm b x+evalCode notCode (fun _=>evalTerm a x)*evalCode notCode (fun _=>evalTerm b x)=_
  rw [not_exact,not_exact]
  by_cases h:evalTerm a x=0 <;> by_cases h':evalTerm b x=0
  · simp [h,h']
  · have h1:evalTerm b x=1:=by omega
    simp [h,h1]
  · have h1:evalTerm a x=1:=by omega
    simp [h1,h']
  · have h1:evalTerm a x=1:=by omega
    have h2:evalTerm b x=1:=by omega
    simp [h1,h2]

/-- Direct truncated predecessor of ordinary binary magnitudes. -/
def predCode:Code 1:=
  .notation (.compose z) (.compose (succ (mul two (.var 0)))) (.compose (mul two (.var 1)))
    (.compose (.var 0))
def predT {n:Nat}(t:Term n):Term n:=.app predCode (fun _=>t)

theorem pred_exact (a:Nat):evalCode predCode (fun _=>a)=a-1:=by
  induction a using Nat.binaryRec' with
  | zero=>
    unfold predCode
    rw [evalCode,recValue]
    simp [capValue,evalCode,evalTerm,z]
  | bit b a ha ih=>
    rw [Nat.bit_val]
    cases b with
    | false=>
      change evalCode predCode (fun _=>2*a)=2*a-1
      have hne:a≠0:=by intro h;have he:=ha h;contradiction
      unfold predCode
      change recValue _ _ _ _ (tail (fun _=>2*a)) (2*a)=_
      have ht:tail (fun _=>2*a)=(tail (fun _=>a):Args 0):=by funext j;exact Fin.elim0 j
      rw [ht,recValue_even _ _ _ _ _ a hne]
      · change 2*evalCode predCode (fun _=>a)+1=_
        rw [ih];omega
      · change 2*evalCode predCode (fun _=>a)+1≤2*a
        rw [ih];omega
    | true=>
      change evalCode predCode (fun _=>2*a+1)=2*a+1-1
      unfold predCode
      change recValue _ _ _ _ (tail (fun _=>2*a+1)) (2*a+1)=_
      rw [recValue_odd]
      · change 2*a=2*a+1-1
        omega
      · change 2*a≤2*a+1
        omega

#print axioms choose_exact
#print axioms eqBit_exact
#print axioms pred_exact
end
end ATG.BinaryPVSelect
