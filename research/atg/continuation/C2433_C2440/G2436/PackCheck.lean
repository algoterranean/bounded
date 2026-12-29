import NormalCheck
namespace G2436
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVBoundedInduction
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVSelect ATG.NativeSharpCode2428
open ATG.AdviceNative2431 G2428
noncomputable section

def dropSecond {α} {n} (x : Fin (n+2)→α) : Fin (n+1)→α :=
 Fin.cases (x 0) (fun j=>x j.succ.succ)

def dropThird {α} {n} (x : Fin (n+3)→α) : Fin (n+2)→α :=
 Fin.cases (x 0) (Fin.cases (x 1) (fun j=>x j.succ.succ.succ))

theorem dropSecond_push {α} {n} (i v : α) (x : Fin n→α) :
 dropSecond (G2420.push i (G2420.push v x))=G2420.push i x := by
 funext j;cases j using Fin.cases <;>rfl

theorem dropThird_push {α} {n} (w i v : α) (x : Fin n→α) :
 dropThird (G2420.push w (G2420.push i (G2420.push v x)))=G2420.push w (G2420.push i x) := by
 funext j;cases j using Fin.cases
 · rfl
 · rename_i k;cases k using Fin.cases <;>rfl

def dummyNormal (A : G2420.Normal H (n+1)) : G2420.Normal H (n+2) :=
 ⟨⟨fun x=>A.bound.run (dropSecond x),
     fun x=>by
       have h:=A.bound.closed (dropSecond x)
       apply H.equiv h
       apply H.U.mono _ H.U.whole
       intro m _
       congr 1
       funext j
       cases j using Fin.cases <;>rfl⟩,
   fun x w=>A.check (dropSecond x) w⟩

def dummyBound (W : Term (n+1)) : Term (n+2) :=
 substTerm (Fin.cases (.var 0) (fun j=>.var j.succ.succ)) W

def dummyCheck (q : Term (n+2)) : Term (n+3) :=
 substTerm (Fin.cases (.var 0) (Fin.cases (.var 1) (fun j=>.var j.succ.succ.succ))) q

theorem dummyBound_exact (W : Term (n+1)) (x : Args (n+2)) :
 evalTerm (dummyBound W) x=evalTerm W (dropSecond x) := by
 rw [dummyBound,eval_subst]
 congr 1
 funext j;cases j using Fin.cases <;>rfl

theorem dummyCheck_exact (q : Term (n+2)) (x : Args (n+3)) :
 evalTerm (dummyCheck q) x=evalTerm q (dropThird x) := by
 rw [dummyCheck,eval_subst]
 congr 1
 funext j;cases j using Fin.cases
 · rfl
 · rename_i k;cases k using Fin.cases <;>rfl

/-- The induction prefix clock has exactly min(length v, length
inclusive t) bits. Its constructor is formed (prefix extraction), not
an external polynomial bound. -/
def partialClock {n} (t : Term n) : Term (n+1) :=
 prefixTerm (.var 0) (minTerm (len (.var 0)) (len (liftTerm (succ (mul (numTerm 2) t)))))

theorem partialClock_exact {n} (t : Term n) (x : Args n) (v : Nat) :
 G2420.bits (evalTerm (partialClock t) (push v x))=
   min (G2420.bits v) (G2420.bits (2*evalTerm t x+1)) := by
 rw [partialClock,prefixTerm_exact,minTerm_exact]
 change G2420.bits (G2420.pref v (min v.size (evalTerm (liftTerm (succ (mul (numTerm 2) t))) (push v x)).size))=_
 rw [lift_exact,size_bits,size_bits]
 change G2420.bits (G2420.pref v (min (G2420.bits v) (G2420.bits (2*evalTerm t x+1))))=_
 exact prefix_paid_length _ _ (Nat.min_le_left _ _)

/-- Actual formed matrix for every partial pack. The parameter order is
[z,v,x_0,...]; the checker enforces precisely the row predicates and the
paid pack size. No existence of any satisfying pack is assumed. -/
theorem partial_pack_formed {H : G2420.Hull} {B : Bridge H} (o : G2420.ArithOps H)
 {n} (t M : Term n) {p : BForm (n+1)} {a : G2420.Sigma H (n+1)}
 (h : Translated B p a) :
 ∃ W : Term (n+1),∃ q : Term (n+2),
    (∀ x v,evalTerm W (push v x)=(evalTerm M x)^min (G2420.bits v) (G2420.bits (2*evalTerm t x+1))) ∧
    ∀ x v z,evalTerm q (push z (push v x))=boolNum
      (G2420.PackCheck (evalTerm M x) (min (G2420.bits v) (G2420.bits (2*evalTerm t x+1))) z
       (fun i w=>w<(a.normal o).bound.run (G2420.push i x)∧(a.normal o).check (G2420.push i x) w=true)) := by
 obtain ⟨W,hW⟩:=normal_bound_formed o h
 obtain ⟨q,hq⟩:=normal_check_formed o h
 let A:=dummyNormal (a.normal o)
 have hb : ∀ x,evalTerm (dummyBound W) x=A.bound.run x := by
   intro x;rw [dummyBound_exact,hW];rfl
 have hc : CheckSpec A (dummyCheck q) := by
   intro x w
   rw [dummyCheck_exact]
   have he:dropThird (push w x)=push w (dropSecond x) := by
     funext j;cases j using Fin.cases
     · rfl
     · rename_i k;cases k using Fin.cases <;>rfl
   rw [he]
   exact hq _ _
 let clock:=partialClock t
 obtain ⟨r,hr⟩:=pack_rows_formed (liftTerm M) clock A (dummyBound W) (dummyCheck q) hb hc
 let bound:=powTerm (liftTerm M) clock
 have hbound : ∀ x v,evalTerm bound (push v x)=
     (evalTerm M x)^min (G2420.bits v) (G2420.bits (2*evalTerm t x+1)) := by
   intro x v;rw [powTerm_exact,lift_exact,partialClock_exact]
 refine ⟨bound,andT (ltT (.var 0) (liftTerm bound)) r,hbound,fun x v z=>?_⟩
 apply andTerm_exact
 · rw [lt_exact,lift_exact,hbound];rfl
 · rw [hr,lift_exact,partialClock_exact]
   apply boolNum_congr
   simp only [A,dummyNormal]
   rfl

#print axioms dummyNormal
#print axioms partialClock_exact
#print axioms partial_pack_formed
end
end G2436
