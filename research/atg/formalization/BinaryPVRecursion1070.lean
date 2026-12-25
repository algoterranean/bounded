import BinaryPVTruncation1070
import BinaryPVSortedRep
import GrammarVPVAxiomSchemas
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
namespace ATG.BinaryPVRecursion1070
open BinaryPVFormation BinaryPVBaseAxioms BinaryPVIteration BinaryPVCut
open BinaryPVSortedRep BinaryPVTruncation1070
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVLanguage
open ATG.CanonicalStrings
noncomputable section

def sumClock {n:Nat}:List (Fin n)→Clock n
  | []=>.zero
  | j::js=>.plus (.input j) (sumClock js)

theorem sumClock_exact {n:Nat}(x:Args n)(js:List (Fin n)):
    clockSize x (sumClock js)=(js.map fun j=>(x j).size).sum:=by
  induction js with
  | nil=>rfl
  | cons j js ih=>simp [sumClock,clockSize,ih]

def budgetClock (n:Nat):Clock n:=.plus (.plus .one .one) (sumClock (List.ofFn id))

theorem budgetClock_exact {n:Nat}(arg:Fin n→Ty)(x:Args n):
    clockSize x (budgetClock n)=budget (decodeEnv arg x):=by
  unfold budgetClock budget
  simp only [clockSize,sumClock_exact,List.map_ofFn,id_eq,decodeEnv,decode_size]
  rw [List.sum_ofFn]
  rfl

def powerClock {n:Nat}(c:Clock n):Nat→Clock n
  | 0=>.one
  | e+1=>.times (powerClock c e) c

theorem powerClock_exact {n:Nat}(c:Clock n)(x:Args n)(e:Nat):
    clockSize x (powerClock c e)=(clockSize x c)^e:=by
  induction e with
  | zero=>rfl
  | succ e ih=>simp [powerClock,clockSize,ih,pow_succ]

/-- Numeric guard for the notation recursion is based on the actual
CN polynomial bit bound. Unlike the local truncation t, this also
bounds the unreduced CN base case, and every earlier clock prefix. -/
def capCode (n e:Nat):Code n:=.compose (sh (clockTerm (powerClock (budgetClock n) e)) one)

theorem capCode_exact {n:Nat}(arg:Fin n→Ty)(x:Args n)(e:Nat):
    evalCode (capCode n e) x=2^(budget (decodeEnv arg x))^e:=by
  change 2^((evalTerm (clockTerm (powerClock (budgetClock n) e)) x).size*Nat.size 1)=_
  rw [Nat.size_one,Nat.mul_one,clock_exact,powerClock_exact,budgetClock_exact arg]

theorem decodeEnv_push {n:Nat}(arg:Fin n→Ty)(y:Nat)(x:Args n):
    decodeEnv (prepend arg) (push y x)=extend y.size (decodeEnv arg x):=by
  funext j
  cases j using Fin.cases<;>rfl

theorem decodeEnv_step {n:Nat}(arg:Fin n→Ty)(z y:Nat)(x:Args n):
    decodeEnv (StepCtx arg) (push z (push y x))=
      extendSort Ty.str (decode .str z) (extend y.size (decodeEnv arg x)):=by
  funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases<;>rfl

def recStep {n:Nat}{arg:Fin n→Ty}(h:Code (n+2))(t:Base (prepend arg)):Code (n+2):=
  .compose (.app truncCode ![.app (baseCode t) (fun j=>.var j.succ),
    .app h (fun j=>.var j)])

theorem recStep_eval {n:Nat}{arg:Fin n→Ty}(h:Code (n+2))(H:Op (n+2) (StepCtx arg) Ty.str)
    (hh:Rep h H)(t:Base (prepend arg))(z y:Nat)(x:Args n):
    decode .str (evalCode (recStep h t) (push z (push y x)))=
      truncate (callH H y.size (decodeEnv arg x) (decode .str z))
        (t.op.run (extend y.size (decodeEnv arg x))) :=by
  have he:evalCode (recStep h t) (push z (push y x))=
      evalCode truncCode ![evalCode (baseCode t) (push y x),evalCode h (push z (push y x))]:=by
    change evalCode truncCode (fun j=>evalTerm (![.app (baseCode t) (fun i=>.var i.succ),.app h (fun i=>.var i)] j) (push z (push y x)))=_
    congr 1
    funext j
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>have h0:j=0:=Fin.eq_zero j;subst j;rfl
  rw [he]
  change asStr (evalCode truncCode ![evalCode (baseCode t) (push y x),evalCode h (push z (push y x))])=_
  rw [trunc_exact]
  have hb:=base_rep t (push y x)
  change (evalCode (baseCode t) (push y x)).size=t.op.run (decodeEnv (prepend arg) (push y x)) at hb
  rw [decodeEnv_push] at hb
  have hH:=hh (push z (push y x))
  change asStr (evalCode h (push z (push y x)))=H.run (decodeEnv (StepCtx arg) (push z (push y x))) at hH
  rw [decodeEnv_step] at hH
  rw [hH,hb]
  rfl

/-- Actual intrinsic PV notation recursion from the previously formed
base and step codes. The source recursion's numeric predecessor is
represented by the actual notation predecessor word itself. -/
def recProgram {n:Nat}{arg:Fin n→Ty}(g:Code n)(h:Code (n+2))(t:Base (prepend arg))(e:Nat):Code (n+1):=
  .notation g (recStep h t) (recStep h t) (capCode (n+1) e)

theorem cap_of_target {n:Nat}{arg:Fin n→Ty}
    (G:Op n arg Ty.str)(H:Op (n+2) (StepCtx arg) Ty.str)(t:Base (prepend arg))(x:Args n)(y v:Nat)
    (hv:decode .str v=recurse G (callH H) t.op (decodeEnv arg x) y.size):
    v≤evalCode (capCode (n+1) (max G.exponent t.op.exponent)) (push y x):=by
  have hB:=recurse_bound G (callH H) t.op (decodeEnv arg x) y.size
  have hlen:v.size≤budget (extend y.size (decodeEnv arg x))^(max G.exponent t.op.exponent):=by
    have he: v.bits.length=(recurse G (callH H) t.op (decodeEnv arg x) y.size).val.length:=
      congrArg (fun s:ATG.GrammarVPVNamed.Str=>s.val.length) hv
    rw [←Nat.size_eq_bits_len,he]
    exact hB
  rw [capCode_exact (prepend arg),decodeEnv_push]
  exact (Nat.lt_size_self v).le.trans (Nat.pow_le_pow_right (by decide) hlen)

theorem recProgram_exact {n:Nat}{arg:Fin n→Ty}(g:Code n)(h:Code (n+2))
    (G:Op n arg Ty.str)(H:Op (n+2) (StepCtx arg) Ty.str)(hg:Rep g G)(hh:Rep h H)
    (t:Base (prepend arg))(x:Args n)(y:Nat):
    decode .str (evalCode (recProgram g h t (max G.exponent t.op.exponent)) (push y x))=
      recurse G (callH H) t.op (decodeEnv arg x) y.size:=by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    let e:=max G.exponent t.op.exponent
    let B:=capCode (n+1) e
    let S:=recStep h t
    let R:=recProgram g h t e
    change decode .str (evalCode R (push y x))=_
    by_cases hy:y=0
    · subst y
      have h0:decode .str (evalCode g x)=recurse G (callH H) t.op (decodeEnv arg x) (Nat.size 0):=by
        rw [Nat.size_zero,recurse]
        exact hg x
      have hcap:=cap_of_target G H t x 0 (evalCode g x) h0
      change decode .str (recValue _ _ _ _ (tail (push 0 x)) 0)=_
      rw [push_tail,recValue_zero _ _ _ _ _ hcap]
      exact h0
    · let u:=y/2
      let z:=evalCode R (push u x)
      have hu:u<y:=by dsimp [u];omega
      have hz:decode .str z=recurse G (callH H) t.op (decodeEnv arg x) u.size:=ih u hu
      have hsize:y.size=u.size+1:=by simpa [u,msp] using size_half y hy
      let v:=evalCode S (push z (push u x))
      have hv:decode .str v=recurse G (callH H) t.op (decodeEnv arg x) y.size:=by
        change decode .str (evalCode (recStep h t) (push z (push u x)))=_
        rw [recStep_eval h H hh t z u x,hz,hsize,recurse]
      have hcap:=cap_of_target G H t x y v hv
      have hz':recValue (evalCode g) (evalCode S) (evalCode S) (evalCode B) x (y/2)=z:=by
        dsimp [z,R,recProgram];rw [evalCode,push_tail,push_zero]
      change decode .str (recValue (evalCode g) (evalCode S) (evalCode S) (evalCode B) (tail (push y x)) y)=_
      rw [push_tail,recValue,dif_neg hy]
      simp only [hz',ite_self]
      change decode .str (capValue v (evalCode B (push y x)))=_
      rw [capValue_eq hcap]
      exact hv

theorem rec_rep {n:Nat}{arg:Fin n→Ty}(g:Code n)(h:Code (n+2))
    (G:Op n arg Ty.str)(H:Op (n+2) (StepCtx arg) Ty.str)(hg:Rep g G)(hh:Rep h H)
    (t:Base (prepend arg)):
    Rep (recProgram g h t (max G.exponent t.op.exponent)) (actualRec G H t):=by
  intro x
  let y:=x 0
  let z:=tail x
  have hx:push y z=x:=by funext j;cases j using Fin.cases<;>rfl
  rw [←hx,recProgram_exact g h G H hg hh t z y,decodeEnv_push]
  rfl

#print axioms recStep_eval
#print axioms recProgram_exact
#print axioms rec_rep
end
end ATG.BinaryPVRecursion1070
