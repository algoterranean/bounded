import MachineStep2438
namespace ATG.C2438
open ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVIteration
open ATG.BinaryPVProof PNP.TM PNP.Strings
set_option maxHeartbeats 1600000

theorem marked_stack_lt_pow (xs:List Symbol):stack xs<4^xs.length := by
  induction xs with
  | nil=>decide
  | cons a xs ih=>
    simp only [stack,List.length_cons,pow_succ]
    have ha:=sym_lt a
    omega

def markNum (s:BitString):Nat:=decodeBits (s++[true])
theorem markPos (s:BitString):0<markNum s := by
  induction s with
  | nil=>decide
  | cons b s ih=>
    change 0<2*markNum s+b.toNat
    omega
theorem markSize (s:BitString):(markNum s).size=s.length+1 := by
  rw [←Nat.size_eq_bits_len,markNum,decode_canon_bits]
  · simp
  · simp [ATG.CanonicalStrings.Canon]

def stackStep (digit:Nat):Code 2 :=
  .compose (chooseT (eqT (.var 1) z) z (pushT (num digit) (.var 0)))
def stackBound:Code 1 := .compose (sh (.var 0) (num 2))
def markStackCode:Code 1 := .notation .zero (stackStep 1) (stackStep 2) stackBound

theorem stackStep_value (digit prev u:Nat):
    evalCode (stackStep digit) (push prev (push u Fin.elim0)) =
      if u=0 then 0 else digit+4*prev := by
  change evalTerm (chooseT (eqT (.var 1) z) z (pushT (num digit) (.var 0))) _=_
  rw [chooseT_value,eqT_value]
  change (if (if u=0 then 1 else 0)=0 then evalTerm (pushT (num digit) (.var 0)) _ else 0)=_
  rw [pushT_exact,num_exact]
  change (if (if u=0 then 1 else 0)=0 then digit+4*prev else 0)=_
  by_cases h:u=0 <;> simp [h]

theorem stackBound_value (a:Nat):
    evalCode stackBound (fun _=>a)=2^(a.size*2) := by
  change 2^(a.size*(evalTerm (num 2:Term 1) (fun _=>a)).size)=_
  rw [num_exact,show Nat.size 2=2 from @Nat.size_pow 1]

theorem markStack_cap (s:BitString):
    stack (s.map bitToSymbol) ≤ evalCode stackBound (fun _=>markNum s) := by
  rw [stackBound_value,markSize]
  have hp:=marked_stack_lt_pow (s.map bitToSymbol)
  rw [List.length_map] at hp
  have he:4^s.length=2^(2*s.length):=by rw [pow_mul];rfl
  rw [he] at hp
  exact hp.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem markStack_exact (s:BitString):
    evalCode markStackCode (fun _=>markNum s)=stack (s.map bitToSymbol) := by
  have recTail : ∀ (a:Nat), tail (fun _ : Fin 1=>a)=Fin.elim0 := by
    intro a; funext j; exact Fin.elim0 j
  induction s with
  | nil=>
    change recValue _ _ _ _ (tail (fun _=>markNum [])) (markNum [])=_
    rw [recTail,show markNum []=1 by decide]
    rw [recValue]
    simp only [show ¬1=0 by decide,dif_neg,show 1/2=0 by decide,show ¬1%2=0 by decide,if_false]
    rw [stackStep_value]
    simp [capValue,stack]
  | cons b s ih=>
    have hu:=markPos s
    let u:=markNum s
    have he:evalCode markStackCode (fun _=>u)=stack (s.map bitToSymbol):=ih
    have hr:recValue (evalCode .zero) (evalCode (stackStep 1)) (evalCode (stackStep 2))
        (evalCode stackBound) Fin.elim0 u=stack (s.map bitToSymbol) := by
      simpa only [markStackCode,evalCode,recTail] using he
    have hpush (v:Nat):push v Fin.elim0=(fun _=>v) := by
      funext j
      cases j using Fin.cases
      · rfl
      · rename_i j; exact Fin.elim0 j
    cases b
    · have hm:markNum (false::s)=2*u:=by change 2*u+0=2*u;omega
      change recValue _ _ _ _ (tail (fun _=>markNum (false::s))) (markNum (false::s))=_
      rw [recTail,hm,recValue_even _ _ _ _ _ _ (by exact Nat.ne_of_gt hu)]
      · rw [hr,stackStep_value,if_neg (Nat.ne_of_gt hu)]
        rfl
      · rw [hr,stackStep_value,if_neg (Nat.ne_of_gt hu),hpush,←hm]
        exact markStack_cap (false::s)
    · have hm:markNum (true::s)=2*u+1:=rfl
      change recValue _ _ _ _ (tail (fun _=>markNum (true::s))) (markNum (true::s))=_
      rw [recTail,hm,recValue_odd]
      · rw [hr,stackStep_value,if_neg (Nat.ne_of_gt hu)]
        rfl
      · rw [hr,stackStep_value,if_neg (Nat.ne_of_gt hu),hpush,←hm]
        exact markStack_cap (true::s)

def markStackT {n:Nat}(w:Term n):Term n:=.app markStackCode (fun _=>w)
def initTerms {n:Nat}(tm:TM n):Fin 4→Term 1 :=
  ![num tm.start.val,topT (markStackT (.var 0)),z,popT (markStackT (.var 0))]
theorem initTerms_exact {n:Nat}(tm:TM n)(s:BitString):
    (fun i=>evalTerm (initTerms tm i) (fun _=>markNum s))=enc (initConfig tm s) := by
  have he:evalTerm (markStackT (.var 0:Term 1)) (fun _=>markNum s)=stack (s.map bitToSymbol):=markStack_exact s
  funext i
  rcases fin4_cases i with h|h|h|h <;> subst i
  · change evalTerm (num tm.start.val) _=tm.start.val
    rw [num_exact]
  · change evalTerm (topT (markStackT (.var 0))) _=_
    rw [topT_exact,he,stack_top]
    cases s <;> rfl
  · cases s <;> rfl
  · change evalTerm (popT (markStackT (.var 0))) _=_
    rw [popT_exact,he,stack_pop]
    cases s <;> rfl

#print axioms markStack_exact
#print axioms initTerms_exact
end ATG.C2438
