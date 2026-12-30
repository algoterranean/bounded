import PackedNonRes
import StateBridge
namespace D2586
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCompare
open ATG.BinaryPVSelect D2554.Formed D2562 D2578
noncomputable section
open Classical
set_option maxHeartbeats 4000000

def andList {n:Nat}:List (Term n)→Term n
  | []=>one
  | a::as=>mul a (andList as)

theorem andList_exact {n:Nat}(as:List (Term n))(e:Args n):
  evalTerm (andList as) e=1 ↔ ∀ a∈as,evalTerm a e=1:=by
  induction as with
  | nil=>simp [andList,evalTerm,evalCode,one,succ,z]
  | cons a as ih=>
    change evalTerm a e*evalTerm (andList as) e=1 ↔ _
    simp [ih]

theorem chooseT_eval {n:Nat}(s a b:Term n)(e:Args n):
  evalTerm (chooseT s a b) e=if evalTerm s e=0 then evalTerm b e else evalTerm a e:=by
  unfold chooseT;rw [evalTerm,eval_vec3,choose_exact]

theorem eval4 {n:Nat}(a b c d:Term n)(e:Args n):
 (fun j=>evalTerm (![a,b,c,d] j) e)=![evalTerm a e,evalTerm b e,evalTerm c e,evalTerm d e]:=by
  funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>rw [Fin.eq_zero j];rfl

theorem eval8 {n:Nat}(a b c d e f g h:Term n)(v:Args n):
 (fun j=>evalTerm (![a,b,c,d,e,f,g,h] j) v)=
 ![evalTerm a v,evalTerm b v,evalTerm c v,evalTerm d v,evalTerm e v,evalTerm f v,evalTerm g v,evalTerm h v]:=by
  funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>cases j using Fin.cases with
          | zero=>rfl
          | succ j=>cases j using Fin.cases with
            | zero=>rfl
            | succ j=>cases j using Fin.cases with
              | zero=>rfl
              | succ j=>rw [Fin.eq_zero j];rfl

-- Actual numeric append at a paid count. For malformed oversized count
-- it clips; the dispatcher rejects that case separately.
def addRow {n:Nat}(s k q r:Term n):Term n:=
  appendCell (frameT s) (indexClockT s k) q r

theorem addRow_exact {n:Nat}(s k q r:Term n)(e:Args n)
    (h:evalTerm k e≤(evalTerm s e).size):
  evalTerm (addRow s k q r) e=
    evalTerm q e + evalTerm r e*(2^(4*(evalTerm s e).size))^(evalTerm k e) :=by
  rw [addRow,appendCell_exact,frame_exact,←size_bits,indexClock_exact,Nat.min_eq_right h]
  rfl

-- 11 intrinsic args: old q,k,n, new q,k,n, tag, row0,row1,row2,s.
-- Count is DB clause occurrences, not proof records.
def q0 : Term 11:=.var 0
def k0 : Term 11:=.var 1
def n0 : Term 11:=.var 2
def q1 : Term 11:=.var 3
def k1 : Term 11:=.var 4
def n1 : Term 11:=.var 5
def tag : Term 11:=.var 6
def r0 : Term 11:=.var 7
def r1 : Term 11:=.var 8
def r2 : Term 11:=.var 9
def s0 : Term 11:=.var 10
def three {n:Nat}:Term n:=succ two

def cf (r:Term 11):Term 11:=fieldT s0 r z
def f1 (r:Term 11):Term 11:=fieldT s0 r one
def f2 (r:Term 11):Term 11:=fieldT s0 r two
def f3 (r:Term 11):Term 11:=fieldT s0 r three
def a0 : Term 11:=addRow s0 k0 q0 r0
def a1 : Term 11:=addRow s0 (succ k0) a0 r1
def a2 : Term 11:=addRow s0 (add k0 two) a1 r2

def rowBound (r:Term 11):Term 11:=leT (succ r) (sh (frameT s0) one)

def common : Term 11:=andList [
  leT k0 (len s0),leT k1 (len s0),
  leT (succ q0) (quota (frameT s0) (indexClockT s0 k0)),
  rowBound r0,rowBound r1,rowBound r2]
def oneRow : Term 11:=andList [
  eqT n0 n1,eqT (succ k0) k1,eqT a0 q1,eqT r1 z,eqT r2 z]
def resRule : Term 11:=andList [
  .app packedResolution ![k0,q0,r0,s0],
  .app rangeCode ![cf r0,n0]]
def weakRule : Term 11:=andList [
  .app packedWeak ![k0,q0,r0,s0],eqT (f3 r0) n0]
def tautRule : Term 11:=andList [
  .app packedTaut ![k0,q0,r0,s0],eqT (f3 r0) n0]
-- Three consecutive clause rows, atomic native extension. r0 fields:
-- clause, signed first old literal, signed second old literal, fresh z.
-- r1,r2 low fields hold the second and third clause; metadata may be
-- ignored safely since the clause occurrence identity is kept.
def extRule : Term 11:=andList [
  eqT n1 (succ n0),eqT k1 (add k0 three),eqT q1 a2,
  .app extCode ![n0,f3 r0,f1 r0,f2 r0,cf r0,cf r1,cf r2,s0],
  leT (succ (succ (mul two (f3 r0)))) (len s0),
  leT (succ (f1 r0)) (len s0),leT (succ (f2 r0)) (len s0),
  leT (succ (oppositeT (f1 r0))) (len s0),
  leT (succ (oppositeT (f2 r0))) (len s0)]
def disp : Term 11:=
  chooseT (eqT tag z) (andList [oneRow,resRule])
    (chooseT (eqT tag one) (andList [oneRow,weakRule])
      (chooseT (eqT tag two) (andList [oneRow,tautRule])
        (chooseT (eqT tag three) extRule z)))
def dispatcher : Code 11:=.compose (andList [common,disp])

-- Standard arithmetic view, retaining all finite clock/width guards.
def B (s:Nat):Nat:=2^(4*s.size)
def addRaw (s k q r:Nat):Nat:=q+r*(B s)^k
def fields (s r j:Nat):Nat:=D2562.digitOf s r j
def commonOK (s k q K r u v:Nat):Prop:=
  k≤s.size ∧ K≤s.size ∧ q<(B s)^k ∧ r<B s ∧ u<B s ∧ v<B s
def singleOK (s k q n K Q N u v r:Nat):Prop:=
  n=N ∧ k+1=K ∧ addRaw s k q r=Q ∧ u=0 ∧ v=0
def resolutionOK (s k q n r:Nat):Prop:=
  evalCode packedResolution ![k,q,r,s]=1 ∧ evalCode rangeCode ![fields s r 0,n]=1
def weakeningOK (s k q n r:Nat):Prop:=
  evalCode packedWeak ![k,q,r,s]=1 ∧ fields s r 3=n
def tautologyOK (s k q n r:Nat):Prop:=
  evalCode packedTaut ![k,q,r,s]=1 ∧ fields s r 3=n
def extOK (s k q n K Q N r u v:Nat):Prop:=
  N=n+1 ∧ K=k+3 ∧ Q=addRaw s (k+2) (addRaw s (k+1) (addRaw s k q r) u) v ∧
  evalCode extCode ![n,fields s r 3,fields s r 1,fields s r 2,fields s r 0,
    fields s u 0,fields s v 0,s]=1 ∧
  2*(fields s r 3)+1 < s.size ∧ fields s r 1 < s.size ∧ fields s r 2 < s.size ∧
  opposite (fields s r 1) < s.size ∧ opposite (fields s r 2) < s.size

def transitionOK (q k n Q K N t r u v s:Nat):Prop:=
  commonOK s k q K r u v ∧
    ((t=0 ∧ singleOK s k q n K Q N u v r ∧ resolutionOK s k q n r) ∨
     (t=1 ∧ singleOK s k q n K Q N u v r ∧ weakeningOK s k q n r) ∨
     (t=2 ∧ singleOK s k q n K Q N u v r ∧ tautologyOK s k q n r) ∨
     (t=3 ∧ extOK s k q n K Q N r u v))

abbrev env (q k n Q K N t r u v s:Nat):Args 11:=![q,k,n,Q,K,N,t,r,u,v,s]

theorem bound_exact (r:Term 11)(e:Args 11):
  evalTerm (rowBound r) e=1 ↔ evalTerm r e<B (evalTerm s0 e):=by
  rw [rowBound,leT_eval]
  change ((if evalTerm r e+1≤2^((evalTerm (frameT s0) e).size*Nat.size 1) then 1 else 0)=1) ↔ _
  rw [frame_exact,Nat.size_one,Nat.mul_one]
  unfold B
  split <;> omega

theorem common_exact (q k n Q K N t r u v s:Nat):
    evalTerm common (env q k n Q K N t r u v s)=1 ↔ commonOK s k q K r u v:=by
  let e:=env q k n Q K N t r u v s
  change evalTerm common e=1 ↔ _
  rw [common,andList_exact]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,leT_eval,bound_exact]
  have hh:evalTerm (quota (frameT s0) (indexClockT s0 k0)) e=(B s)^(min s.size k):=by
    rw [quota_exact,frame_exact,←size_bits,indexClock_exact]
    rfl
  rw [hh]
  change ((if k≤s.size then 1 else 0)=1 ∧ (if K≤s.size then 1 else 0)=1 ∧
    (if q+1≤(B s)^(min s.size k) then 1 else 0)=1 ∧ r<B s ∧ u<B s ∧ v<B s) ↔ _
  by_cases hk:k≤s.size
  · rw [Nat.min_eq_right hk]
    simp [hk,commonOK,Nat.succ_le_iff]
  · simp [hk,commonOK]

theorem single_exact (q k n Q K N t r u v s:Nat)(hk:k≤s.size):
    evalTerm oneRow (env q k n Q K N t r u v s)=1 ↔ singleOK s k q n K Q N u v r:=by
  let e:=env q k n Q K N t r u v s
  change evalTerm oneRow e=1 ↔ _
  rw [oneRow,andList_exact]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,eqT_eval]
  have h:evalTerm a0 e=addRaw s k q r:=by
    rw [a0,addRow_exact]
    · rfl
    · exact hk
  rw [h]
  change ((if n=N then 1 else 0)=1 ∧ (if k+1=K then 1 else 0)=1 ∧
    (if addRaw s k q r=Q then 1 else 0)=1 ∧ (if u=0 then 1 else 0)=1 ∧
    (if v=0 then 1 else 0)=1) ↔ _
  simp [singleOK]

theorem res_exact (q k n Q K N t r u v s:Nat):
    evalTerm resRule (env q k n Q K N t r u v s)=1 ↔ resolutionOK s k q n r:=by
  let e:=env q k n Q K N t r u v s
  change evalTerm resRule e=1 ↔ _
  rw [resRule,andList_exact]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  change evalCode packedResolution (fun j=>evalTerm (![k0,q0,r0,s0] j) e)=1 ∧
    evalCode rangeCode (fun j=>evalTerm (![cf r0,n0] j) e)=1 ↔ _
  rw [eval4,eval_vec2,cf,field_exact]
  rfl

theorem weak_exact (q k n Q K N t r u v s:Nat):
    evalTerm weakRule (env q k n Q K N t r u v s)=1 ↔ weakeningOK s k q n r:=by
  let e:=env q k n Q K N t r u v s
  change evalTerm weakRule e=1 ↔ _
  rw [weakRule,andList_exact]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,eqT_eval]
  change evalCode packedWeak (fun j=>evalTerm (![k0,q0,r0,s0] j) e)=1 ∧
    (if evalTerm (f3 r0) e=n then 1 else 0)=1 ↔ _
  rw [eval4,f3,field_exact]
  change evalCode packedWeak ![k,q,r,s]=1 ∧
    (if fields s r 3=n then 1 else 0)=1 ↔ _
  simp [weakeningOK]

theorem taut_exact (q k n Q K N t r u v s:Nat):
    evalTerm tautRule (env q k n Q K N t r u v s)=1 ↔ tautologyOK s k q n r:=by
  let e:=env q k n Q K N t r u v s
  change evalTerm tautRule e=1 ↔ _
  rw [tautRule,andList_exact]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,eqT_eval]
  change evalCode packedTaut (fun j=>evalTerm (![k0,q0,r0,s0] j) e)=1 ∧
    (if evalTerm (f3 r0) e=n then 1 else 0)=1 ↔ _
  rw [eval4,f3,field_exact]
  change evalCode packedTaut ![k,q,r,s]=1 ∧
    (if fields s r 3=n then 1 else 0)=1 ↔ _
  simp [tautologyOK]

theorem extension_exact (q k n Q K N t r u v s:Nat)(hk:k≤s.size)(hK:K≤s.size):
    evalTerm extRule (env q k n Q K N t r u v s)=1 ↔ extOK s k q n K Q N r u v:=by
  let e:=env q k n Q K N t r u v s
  change evalTerm extRule e=1 ↔ _
  rw [extRule,andList_exact]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,eqT_eval,leT_eval]
  have ha:evalTerm a0 e=addRaw s k q r:=by rw [a0,addRow_exact];rfl;exact hk
  have happ (h:k+3=K):evalTerm a2 e=addRaw s (k+2) (addRaw s (k+1) (addRaw s k q r) u) v:=by
    rw [a2,addRow_exact,a1,addRow_exact,ha]
    · rfl
    · change k+1≤s.size;omega
    · change k+2≤s.size;omega
  have hf0 (a:Term 11):evalTerm (cf a) e=fields s (evalTerm a e) 0:=field_exact _ _ _ _
  have hf1 (a:Term 11):evalTerm (f1 a) e=fields s (evalTerm a e) 1:=field_exact _ _ _ _
  have hf2 (a:Term 11):evalTerm (f2 a) e=fields s (evalTerm a e) 2:=field_exact _ _ _ _
  have hf3 (a:Term 11):evalTerm (f3 a) e=fields s (evalTerm a e) 3:=field_exact _ _ _ _
  change ((if N=n+1 then 1 else 0)=1 ∧ (if K=k+3 then 1 else 0)=1 ∧
    (if Q=evalTerm a2 e then 1 else 0)=1 ∧
    evalCode extCode (fun j=>evalTerm (![n0,f3 r0,f1 r0,f2 r0,cf r0,cf r1,cf r2,s0] j) e)=1 ∧
    (if 2*evalTerm (f3 r0) e+1+1≤s.size then 1 else 0)=1 ∧
    (if evalTerm (f1 r0) e+1≤s.size then 1 else 0)=1 ∧
    (if evalTerm (f2 r0) e+1≤s.size then 1 else 0)=1 ∧
    (if evalTerm (oppositeT (f1 r0)) e+1≤s.size then 1 else 0)=1 ∧
    (if evalTerm (oppositeT (f2 r0)) e+1≤s.size then 1 else 0)=1) ↔ _
  rw [eval8,oppositeT_exact,oppositeT_exact,hf0,hf0,hf0,hf1,hf2,hf3]
  change ((if N=n+1 then 1 else 0)=1 ∧ (if K=k+3 then 1 else 0)=1 ∧
    (if Q=evalTerm a2 e then 1 else 0)=1 ∧
    evalCode extCode ![n,fields s r 3,fields s r 1,fields s r 2,fields s r 0,fields s u 0,fields s v 0,s]=1 ∧
    (if 2*fields s r 3+1+1≤s.size then 1 else 0)=1 ∧
    (if fields s r 1+1≤s.size then 1 else 0)=1 ∧
    (if fields s r 2+1≤s.size then 1 else 0)=1 ∧
    (if opposite (fields s r 1)+1≤s.size then 1 else 0)=1 ∧
    (if opposite (fields s r 2)+1≤s.size then 1 else 0)=1) ↔ _
  by_cases h:k+3=K
  · rw [happ h]
    simp [extOK,h,eq_comm,Nat.succ_le_iff]
  · have h' : K≠k+3:=fun e=>h e.symm
    simp [extOK,h']

theorem dispatcher_exact (q k n Q K N t r u v s:Nat):
  evalCode dispatcher (env q k n Q K N t r u v s)=1 ↔ transitionOK q k n Q K N t r u v s:=by
  let e:=env q k n Q K N t r u v s
  change evalTerm (andList [common,disp]) e=1 ↔ _
  rw [andList_exact]
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  rw [show evalTerm common e=1 ↔ commonOK s k q K r u v from common_exact _ _ _ _ _ _ _ _ _ _ _]
  change commonOK s k q K r u v ∧ evalTerm disp e=1 ↔ _
  unfold transitionOK
  apply and_congr_right
  intro h
  have hk:=h.1
  have hK:=h.2.1
  rw [disp,chooseT_eval,chooseT_eval,chooseT_eval,chooseT_eval,eqT_eval,eqT_eval,eqT_eval,eqT_eval]
  change (if (if t=0 then 1 else 0)=0 then
    (if (if t=1 then 1 else 0)=0 then
      (if (if t=2 then 1 else 0)=0 then
        (if (if t=3 then 1 else 0)=0 then 0 else evalTerm extRule e)
      else evalTerm (andList [oneRow,tautRule]) e)
    else evalTerm (andList [oneRow,weakRule]) e)
    else evalTerm (andList [oneRow,resRule]) e)=1 ↔ _
  by_cases ht0:t=0
  · simp [ht0,andList_exact]
    exact and_congr (single_exact _ _ _ _ _ _ _ _ _ _ _ hk) (res_exact _ _ _ _ _ _ _ _ _ _ _)
  · by_cases ht1:t=1
    · simp [ht1,andList_exact]
      exact and_congr (single_exact _ _ _ _ _ _ _ _ _ _ _ hk) (weak_exact _ _ _ _ _ _ _ _ _ _ _)
    · by_cases ht2:t=2
      · simp [ht2,andList_exact]
        exact and_congr (single_exact _ _ _ _ _ _ _ _ _ _ _ hk) (taut_exact _ _ _ _ _ _ _ _ _ _ _)
      · by_cases ht3:t=3
        · simp [ht3]
          exact extension_exact _ _ _ _ _ _ _ _ _ _ _ hk hK
        · simp [ht0,ht1,ht2,ht3]

#print axioms dispatcher_exact
#print axioms andList_exact
#print axioms addRow_exact
end
end D2586
