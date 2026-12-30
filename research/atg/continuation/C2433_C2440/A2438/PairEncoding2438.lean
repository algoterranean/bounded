import MarkedWord2438
import PNP.Complexity.ForwardNP.Foundations
namespace ATG.C2438
open ATG.C2430 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVIteration ATG.BinaryPVProof
open PNP.TM PNP.Strings PNP.Complexity
set_option maxHeartbeats 1600000

def dblStep (digit:Nat):Code 2 :=
  .compose (chooseT (eqT (.var 1) z) one (pushT (num digit) (.var 0)))
def dblCode:Code 1 := .notation .zero (dblStep 0) (dblStep 3) stackBound
theorem dblStep_exact (digit prev u:Nat):
    evalCode (dblStep digit) (push prev (push u Fin.elim0)) =
      if u=0 then 1 else digit+4*prev := by
  change evalTerm (chooseT (eqT (.var 1) z) one (pushT (num digit) (.var 0))) _=_
  rw [chooseT_value,eqT_value]
  change (if (if u=0 then 1 else 0)=0 then evalTerm (pushT (num digit) (.var 0)) _ else 1)=_
  rw [pushT_exact,num_exact]
  change (if (if u=0 then 1 else 0)=0 then digit+4*prev else 1)=_
  by_cases h:u=0 <;> simp [h]

theorem dblCap (s:BitString):
    markNum (dbl s) ≤ evalCode stackBound (fun _=>markNum s) := by
  rw [stackBound_value,markSize]
  have h:markNum (dbl s)<2^(markNum (dbl s)).size:=Nat.size_le.mp (Nat.le_refl _)
  rw [markSize,dbl_length] at h
  exact h.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem dblCode_exact (s:BitString):
    evalCode dblCode (fun _=>markNum s)=markNum (dbl s) := by
  have recTail : ∀ (a:Nat), tail (fun _ : Fin 1=>a)=Fin.elim0 := by
    intro a; funext j; exact Fin.elim0 j
  induction s with
  | nil=>
    change recValue _ _ _ _ (tail (fun _=>markNum [])) (markNum [])=_
    rw [recTail,show markNum []=1 by decide]
    rw [recValue]
    simp only [show ¬1=0 by decide,dif_neg,show 1/2=0 by decide,show ¬1%2=0 by decide,if_false]
    rw [dblStep_exact]
    simp [capValue]
    change capValue 1 (evalCode stackBound (push 1 Fin.elim0))=1
    apply capValue_eq
    have he:push 1 Fin.elim0=(fun _=>1) := by funext j;cases j using Fin.cases; rfl;rename_i j;exact Fin.elim0 j
    rw [he,stackBound_value]
    exact Nat.one_le_pow _ _ (by decide)
  | cons b s ih=>
    have hu:=markPos s
    let u:=markNum s
    have he:evalCode dblCode (fun _=>u)=markNum (dbl s):=ih
    have hr:recValue (evalCode .zero) (evalCode (dblStep 0)) (evalCode (dblStep 3))
        (evalCode stackBound) Fin.elim0 u=markNum (dbl s) := by
      simpa only [dblCode,evalCode,recTail] using he
    have hpush (v:Nat):push v Fin.elim0=(fun _=>v) := by
      funext j
      cases j using Fin.cases
      · rfl
      · rename_i j; exact Fin.elim0 j
    cases b
    · have hm:markNum (false::s)=2*u:=by change 2*u+0=2*u;omega
      have hv:markNum (dbl (false::s))=0+4*markNum (dbl s):=by
        change 2*(2*markNum (dbl s)+0)+0=_
        omega
      change recValue _ _ _ _ (tail (fun _=>markNum (false::s))) (markNum (false::s))=_
      rw [recTail,hm,recValue_even _ _ _ _ _ _ (by exact Nat.ne_of_gt hu)]
      · rw [hr,dblStep_exact,if_neg (Nat.ne_of_gt hu),hv]
      · rw [hr,dblStep_exact,if_neg (Nat.ne_of_gt hu),hpush,←hm,←hv]
        exact dblCap (false::s)
    · have hm:markNum (true::s)=2*u+1:=rfl
      have hv:markNum (dbl (true::s))=3+4*markNum (dbl s):=by
        change 2*(2*markNum (dbl s)+1)+1=_
        omega
      change recValue _ _ _ _ (tail (fun _=>markNum (true::s))) (markNum (true::s))=_
      rw [recTail,hm,recValue_odd]
      · rw [hr,dblStep_exact,if_neg (Nat.ne_of_gt hu),hv]
      · rw [hr,dblStep_exact,if_neg (Nat.ne_of_gt hu),hpush,←hm,←hv]
        exact dblCap (true::s)

theorem markAppend (s t:BitString):
    markNum (s++t)=decodeBits s+2^s.length*markNum t := by
  induction s with
  | nil=>simp [decodeBits]
  | cons a s ih=>
    change 2*markNum (s++t)+a.toNat=(2*decodeBits s+a.toNat)+2^(s.length+1)*markNum t
    rw [ih,pow_succ,Nat.mul_add]
    rw [show (2^s.length*2)*markNum t=2*(2^s.length*markNum t) by rw [Nat.mul_assoc,Nat.mul_left_comm]]
    omega

theorem decode_lt (s:BitString):decodeBits s<2^s.length := by
  induction s with
  | nil=>decide
  | cons b bs ih=>
    simp only [decodeBits,List.length_cons,pow_succ]
    cases b <;> simp at * <;> omega

theorem markLow (s:BitString):markNum s%2^s.length=decodeBits s := by
  have h:=markAppend s []
  simp only [List.append_nil,show markNum []=1 by decide,Nat.mul_one] at h
  rw [h,Nat.add_mod_right,Nat.mod_eq_of_lt (decode_lt s)]
theorem markClock (s:BitString):((markNum s)/2).size=s.length := by
  have h:=size_half (markNum s) (Nat.ne_of_gt (markPos s))
  rw [markSize] at h
  simpa [msp] using Nat.add_right_cancel h.symm

def appendT {n:Nat}(a b:Term n):Term n :=
  let c:=ms a one
  add (lowT c a) (mul (sh c one) b)
theorem appendT_exact {n:Nat}(a b:Term n)(x:Args n)(s t:BitString)
    (ha:evalTerm a x=markNum s)(hb:evalTerm b x=markNum t):
    evalTerm (appendT a b) x=markNum (s++t) := by
  change evalTerm (lowT (ms a one) a) x+
    2^((evalTerm (ms a one) x).size*Nat.size 1)*evalTerm b x=_
  rw [lowT_exact,Nat.size_one,Nat.mul_one]
  change evalTerm a x%2^((evalTerm a x)/2).size+
    2^((evalTerm a x)/2).size*evalTerm b x=_
  rw [ha,hb,markClock,markLow,markAppend]

def pairT {n:Nat}(a b:Term n):Term n :=
  appendT (.app dblCode (fun _=>a)) (pushT (num 2) b)
theorem pairT_exact {n:Nat}(a b:Term n)(x:Args n)(s t:BitString)
    (ha:evalTerm a x=markNum s)(hb:evalTerm b x=markNum t):
    evalTerm (pairT a b) x=markNum (encodeSD s t) := by
  unfold pairT encodeSD
  apply appendT_exact
  · change evalCode dblCode (fun _=>evalTerm a x)=_
    rw [ha,dblCode_exact]
  · rw [pushT_exact,num_exact,hb]
    change 2+4*markNum t=2*(2*markNum t+1)+0
    omega
#print axioms dblCode_exact
#print axioms pairT_exact
end ATG.C2438

namespace ATG.C2438
open ATG.C2430 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVIteration ATG.BinaryPVProof
open PNP.TM PNP.Strings PNP.Complexity

def rawMarkT {n:Nat}(a:Term n):Term n:=add a (sh a one)
theorem rawMarkT_exact {n:Nat}(a:Term n)(x:Args n):
    evalTerm (rawMarkT a) x=markNum (evalTerm a x).bits := by
  have h:=markAppend (evalTerm a x).bits []
  rw [List.append_nil,decode_bits,show markNum []=1 by decide,Nat.mul_one,Nat.size_eq_bits_len] at h
  change evalTerm a x+2^((evalTerm a x).size*Nat.size 1)=_
  rw [Nat.size_one,Nat.mul_one,h]

def tupleMark : (n:Nat)→Term n
  | 0=>one
  | n+1=>pairT (rawMarkT (.var 0)) (weaken (tupleMark n))
def rawTuple : {n:Nat}→Args n→BitString
  | 0,_=>[]
  | _+1,x=>encodeSD (x 0).bits (rawTuple (tail x))
theorem tupleMark_exact : {n:Nat}→(x:Args n)→evalTerm (tupleMark n) x=markNum (rawTuple x)
  | 0,_=>rfl
  | n+1,x=>by
    unfold tupleMark rawTuple
    apply pairT_exact
    · exact rawMarkT_exact (.var 0) x
    · have hx:push (x 0) (tail x)=x:=by funext j;cases j using Fin.cases <;>rfl
      rw [←hx,eval_weaken]
      exact tupleMark_exact (tail x)

theorem wordMark_of_pos (w:Nat)(hw:0<w):∃ s:BitString,markNum s=w := by
  induction w using Nat.strong_induction_on with
  | h w ih=>
    by_cases h1:w=1
    · exact ⟨[],by simp [h1,markNum,decodeBits]⟩
    · have hb:0<w/2:=by omega
      obtain ⟨s,hs⟩:=ih (w/2) (by omega) hb
      by_cases he:w%2=0
      · refine ⟨false::s,?_⟩
        change 2*markNum s+0=w
        rw [hs];omega
      · refine ⟨true::s,?_⟩
        change 2*markNum s+1=w
        rw [hs];omega
#print axioms tupleMark_exact
#print axioms wordMark_of_pos
end ATG.C2438
