import OverflowModel3638
import SelectBase3638
namespace G3638
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCut
open ATG.BinaryPVSelect ATG.BinaryPVSharpSearch1071 ATG.BinaryPVIteration
noncomputable section
set_option maxHeartbeats 4000000

-- Although arbitrary code can depend on the overflow completion, this
-- specific conditional code does not: every real branch fits a+b.
theorem alt_choose3638 (s a b:Nat):altCode chooseCode ![s,a,b]=if s=0 then b else a:=by
  unfold chooseCode
  rw [altCode,altRec]
  by_cases h:s=0
  · rw [dif_pos (show (![s,a,b]:Args 3) 0=0 from h)]
    change min b (a+b)=_
    rw [min_eq_left (Nat.le_add_left b a),if_pos h]
  · rw [dif_neg (show (![s,a,b]:Args 3) 0≠0 from h)]
    simp only [ite_self]
    change min a (a+b)=_
    rw [min_eq_left (Nat.le_add_right a b),if_neg h]

theorem alt_step3638 {n:Nat}(p:Code (n+1))(r j:Nat)(x:Args n):
    altCode (selectStep p) (stepArgs r j x)=
      if r=0 then if altCode p (push j x)=0 then 0 else j+1 else r:=by
  change altCode chooseCode (fun i=>altTerm
    (![.var 0,.var 0,chooseT (.app p (fun k=>.var k.succ)) (succ (.var 1)) z] i) (stepArgs r j x))=_
  have he:(fun i=>altTerm
    (![.var 0,.var 0,chooseT (.app p (fun k=>.var k.succ)) (succ (.var 1)) z] i) (stepArgs r j x))
      =![r,r,altCode chooseCode ![altCode p (push j x),j+1,0]]:=by
    funext i;fin_cases i
    · rfl
    · rfl
    · change altCode chooseCode _=_
      congr 1;funext k;fin_cases k <;> rfl
  rw [he,alt_choose3638,alt_choose3638]
  try rfl

def altStage3638 {n:Nat}(p:Code (n+1))(x:Args n):Nat→Nat
  | 0=>0
  | k+1=>if altStage3638 p x k=0 then
      if altCode p (push k x)=0 then 0 else k+1
    else altStage3638 p x k

theorem altStage_spec3638 {n:Nat}(p:Code (n+1))(x:Args n)(k:Nat):
    altStage3638 p x k≤k ∧
      (altStage3638 p x k=0↔¬∃ j<k,altCode p (push j x)≠0)∧
      (altStage3638 p x k≠0→altCode p (push (altStage3638 p x k-1) x)≠0):=by
  induction k with
  | zero=>simp [altStage3638]
  | succ k ih=>
    rw [altStage3638]
    by_cases h:altStage3638 p x k=0
    · rw [if_pos h]
      have hn:¬∃ j<k,altCode p (push j x)≠0:=ih.2.1.mp h
      by_cases he:altCode p (push k x)=0
      · rw [if_pos he]
        refine ⟨Nat.zero_le _,?_ ,by simp⟩
        simp only [true_iff]
        rintro ⟨j,hj,hp⟩
        by_cases hjk:j=k
        · subst j;exact hp he
        · exact hn ⟨j,by omega,hp⟩
      · rw [if_neg he]
        exact ⟨le_rfl,⟨by omega,fun hno=>False.elim (hno ⟨k,by omega,he⟩)⟩,by simpa using he⟩
    · rw [if_neg h]
      refine ⟨by omega,⟨by simp [h],fun hn=>?_⟩,ih.2.2⟩
      exact (h (ih.2.1.mpr (fun ⟨j,hj,hp⟩=>hn ⟨j,by omega,hp⟩))).elim

theorem alt_stepCode3638 {n:Nat}(h:Code (n+2))(r u:Nat)(x:Args n):
    altCode (stepCode h) (stepArgs r u x)=altCode h (stepArgs r u.size x):=by
  change altCode h _=altCode h _
  congr 1
  funext j;cases j using Fin.cases
  · rfl
  · rename_i j;cases j using Fin.cases <;> rfl

-- The literal first-match search bound is actually respected in this
-- alternative model on Nat, even with arbitrary alt interpretation of p.
theorem alt_selectRaw3638 {n:Nat}(p:Code (n+1))(x:Args n)(c:Nat):
    altCode (selectRaw p) (push c x)=altStage3638 p x c.size:=by
  induction c using Nat.strong_induction_on with
  | h c ih=>
    by_cases hc:c=0
    · subst c
      change altRec _ _ _ _ (tail (push 0 x)) 0=altStage3638 p x (Nat.size 0)
      rw [push_tail,altRec,dif_pos rfl,Nat.size_zero]
      change min 0 _=0
      exact Nat.zero_min _
    · have hsize:c.size=(c/2).size+1:=by simpa [msp] using size_half c hc
      have hlt:c/2<c:=by omega
      have hh:=ih (c/2) hlt
      change altRec _ _ _ _ (tail (push c x)) c=altStage3638 p x c.size
      rw [push_tail,altRec,dif_neg hc]
      have he:altRec (altCode (.compose z)) (altCode (stepCode (selectStep p)))
        (altCode (stepCode (selectStep p))) (altCode (.compose (len (.var 0)))) x (c/2)=altStage3638 p x (c/2).size:=by
        simpa only [selectRaw,iterCode,altCode,push_zero,push_tail] using hh
      simp only [he,ite_self]
      change min (altCode (stepCode (selectStep p)) (stepArgs (altStage3638 p x (c/2).size) (c/2) x)) c.size=_
      rw [alt_stepCode3638,alt_step3638]
      change min (altStage3638 p x ((c/2).size+1)) c.size=_
      rw [←hsize]
      exact min_eq_left (altStage_spec3638 p x c.size).1

theorem alt_selectRaw_sentinel3638 {n:Nat}(p:Code (n+1))(x:Args n)(c:Nat):
    altCode (selectRaw p) (push c x)≤c.size∧
      (altCode (selectRaw p) (push c x)=0↔¬∃j<c.size,altCode p (push j x)≠0)∧
      (altCode (selectRaw p) (push c x)≠0→altCode p (push (altCode (selectRaw p) (push c x)-1) x)≠0):=by
  rw [alt_selectRaw3638]
  exact altStage_spec3638 p x c.size

#print axioms alt_choose3638
#print axioms alt_step3638
#print axioms altStage_spec3638
#print axioms alt_stepCode3638
#print axioms alt_selectRaw3638
#print axioms alt_selectRaw_sentinel3638
end
end G3638
