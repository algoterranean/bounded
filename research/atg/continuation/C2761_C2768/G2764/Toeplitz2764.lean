import BinaryPVIteration
import BinaryPVCompare
namespace ATG.G2764.Native
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVGrammarBits ATG.BinaryPVNamedPower
noncomputable section

-- z,j,y,r,i. Actual row j of fixed Toeplitz hash toggles when both bits 1.
def pairBit : Term 5:=mul (bitT (.var 2) (.var 1)) (bitT (.var 3) (add (.var 4) (.var 1)))
def toeStep : Code 5:=.compose (chooseT pairBit (notT (.var 0)) (.var 0))
def toeCode : Code 4:=iterCode (.compose z) toeStep (.compose one)
def state (y r i:Nat)(j:Nat):Nat:=stage (.compose z) toeStep ![y,r,i] j

def b (x j:Nat):Nat:=x/2^j%2

theorem bit_eval {n} (a j:Term n)(e:Args n):evalTerm (bitT a j) e=b (evalTerm a e) (evalTerm j e):=by
  unfold bitT;rw [evalTerm,eval_vec2,bitCode_exact];rfl

theorem step_exact (z j y r i:Nat):evalCode toeStep (stepArgs z j ![y,r,i])=
    if b y j*b r (i+j)=0 then z else if z=0 then 1 else 0:=by
  let e:=stepArgs z j ![y,r,i]
  change evalTerm (chooseT pairBit (notT (.var 0)) (.var 0)) e=_
  unfold chooseT
  rw [evalTerm,eval_vec3,choose_exact]
  unfold pairBit
  change (if evalTerm (bitT (.var 2) (.var 1)) e*evalTerm (bitT (.var 3) (add (.var 4) (.var 1))) e=0 then z else evalTerm (notT (.var 0)) e)=_
  rw [bit_eval,bit_eval]
  change (if b y j*b r (i+j)=0 then z else evalCode notCode (fun _=>z))=_
  rw [not_exact]

theorem state_bit (y r i j:Nat):state y r i j≤1:=by
  induction j with
  | zero=>change 0≤1;omega
  | succ j ih=>
    change evalCode toeStep (stepArgs (state y r i j) j ![y,r,i])≤1
    rw [step_exact];split <;> (try split) <;> omega

def xorRows (y r i:Nat):Nat→Bool
  | 0=>false
  | j+1=> xorRows y r i j != ((b y j*b r (i+j))=1)

theorem state_exact (y r i j:Nat):state y r i j=(xorRows y r i j).toNat:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change evalCode toeStep (stepArgs (state y r i j) j ![y,r,i])=_
    rw [step_exact,ih]
    have hb:b y j*b r (i+j)≤1:=by
      have h1:b y j≤1:=by unfold b;omega
      have h2:b r (i+j)≤1:=by unfold b;omega
      exact Nat.mul_le_mul h1 h2
    cases hq:xorRows y r i j <;> by_cases hz:b y j*b r (i+j)=0 <;> simp [xorRows,hq,hz,show b y j*b r (i+j)=1↔¬b y j*b r (i+j)=0 by omega]

theorem actual_toeplitz (d y r i:Nat):evalCode toeCode (push d ![y,r,i])=(xorRows y r i d.size).toNat:=by
  rw [toeCode,iter_eval]
  · exact state_exact _ _ _ _
  · intro c;exact state_bit _ _ _ _

#print axioms step_exact
#print axioms state_bit
#print axioms state_exact
#print axioms actual_toeplitz
end
end ATG.G2764.Native
