import StandardLaws
namespace D2602
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open D2554.Formed D2554.Literal D2586
noncomputable section
set_option maxHeartbeats 3000000

def qt {n:Nat}(s x:Term n):Term n:=qTerm s x
def pr {n:Nat}(s x j p:Term n):Term n:=pTerm s x j p
def dg {n:Nat}(s x j p:Term n):Term n:=dTerm s x j p
def ap {n:Nat}(s x p r:Term n):Term n:=aTerm s (ms x one) p r

def baseBoundF : Form 2:=.le z (qt (.var 0) (.var 1))
def baseStrictF : Form 1:=.le (succ z) (qt (.var 0) z)
def baseEmptyF : Form 1:=.not (.le (succ (.var 0)) (len z))
def halfGuardF : Form 2:=.imp (.le (len (.var 0)) (len (.var 1)))
  (.le (len (ms (.var 0) one)) (len (.var 1)))
def splitIndexF : Form 2:=
  .imp (.not (.eq (.var 0) z)) (.imp (.le (succ (.var 1)) (len (.var 0)))
    (.or (.le (succ (.var 1)) (len (ms (.var 0) one)))
      (.eq (.var 1) (len (ms (.var 0) one)))))
-- context s,x,p,r
def rowBoundF : Form 4:=
  .imp (.not (.eq (.var 1) z))
    (.imp (.le (succ (.var 2)) (qt (.var 0) (ms (.var 1) one)))
      (.imp (.le (succ (.var 3)) (qt (.var 0) one))
        (.le (succ (ap (.var 0) (.var 1) (.var 2) (.var 3))) (qt (.var 0) (.var 1)))))
-- context s,x,t,p,r
def outerBoundF : Form 5:=
  .imp (.not (.eq (.var 1) z))
    (.imp (.le (succ (.var 3)) (qt (.var 0) (ms (.var 1) one)))
      (.imp (.le (succ (.var 4)) (qt (.var 0) one))
        (.imp (.le (len (.var 1)) (len (.var 2)))
          (.le (ap (.var 0) (.var 1) (.var 3) (.var 4)) (qt (.var 0) (.var 2))))))
-- context s,x,j,p,r
def oldRowsF : Form 5:=
  .imp (.not (.eq (.var 1) z))
    (.imp (.le (succ (.var 2)) (len (ms (.var 1) one)))
      (.and (.eq (pr (.var 0) (.var 1) (.var 2) (ap (.var 0) (.var 1) (.var 3) (.var 4)))
                 (pr (.var 0) (ms (.var 1) one) (.var 2) (.var 3)))
            (.eq (dg (.var 0) (.var 1) (.var 2) (ap (.var 0) (.var 1) (.var 3) (.var 4)))
                 (dg (.var 0) (ms (.var 1) one) (.var 2) (.var 3)))))
-- context s,x,p,r
def newRowsF : Form 4:=
  .imp (.not (.eq (.var 1) z))
    (.imp (.le (succ (.var 2)) (qt (.var 0) (ms (.var 1) one)))
      (.imp (.le (succ (.var 3)) (qt (.var 0) one))
        (.and (.eq (pr (.var 0) (.var 1) (len (ms (.var 1) one)) (ap (.var 0) (.var 1) (.var 2) (.var 3)))
                   (.var 2))
              (.eq (dg (.var 0) (.var 1) (len (ms (.var 1) one)) (ap (.var 0) (.var 1) (.var 2) (.var 3)))
                   (.var 3)))))

def baseBoundOpen : ATG.BinaryPVOpenInduction.OpenFormula 2:=.le z (qt (.var 0) (.var 1))
def baseStrictOpen : ATG.BinaryPVOpenInduction.OpenFormula 1:=.le (succ z) (qt (.var 0) z)
def baseEmptyOpen : ATG.BinaryPVOpenInduction.OpenFormula 1:=.not (.le (succ (.var 0)) (len z))
def halfGuardOpen : ATG.BinaryPVOpenInduction.OpenFormula 2:=.imp (.le (len (.var 0)) (len (.var 1)))
  (.le (len (ms (.var 0) one)) (len (.var 1)))
def splitIndexOpen : ATG.BinaryPVOpenInduction.OpenFormula 2:=
  .imp (.not (.eq (.var 0) z)) (.imp (.le (succ (.var 1)) (len (.var 0)))
    (.or (.le (succ (.var 1)) (len (ms (.var 0) one)))
      (.eq (.var 1) (len (ms (.var 0) one)))))
-- context s,x,p,r
def rowBoundOpen : ATG.BinaryPVOpenInduction.OpenFormula 4:=
  .imp (.not (.eq (.var 1) z))
    (.imp (.le (succ (.var 2)) (qt (.var 0) (ms (.var 1) one)))
      (.imp (.le (succ (.var 3)) (qt (.var 0) one))
        (.le (succ (ap (.var 0) (.var 1) (.var 2) (.var 3))) (qt (.var 0) (.var 1)))))
-- context s,x,t,p,r
def outerBoundOpen : ATG.BinaryPVOpenInduction.OpenFormula 5:=
  .imp (.not (.eq (.var 1) z))
    (.imp (.le (succ (.var 3)) (qt (.var 0) (ms (.var 1) one)))
      (.imp (.le (succ (.var 4)) (qt (.var 0) one))
        (.imp (.le (len (.var 1)) (len (.var 2)))
          (.le (ap (.var 0) (.var 1) (.var 3) (.var 4)) (qt (.var 0) (.var 2))))))
-- context s,x,j,p,r
def oldRowsOpen : ATG.BinaryPVOpenInduction.OpenFormula 5:=
  .imp (.not (.eq (.var 1) z))
    (.imp (.le (succ (.var 2)) (len (ms (.var 1) one)))
      (.and (.eq (pr (.var 0) (.var 1) (.var 2) (ap (.var 0) (.var 1) (.var 3) (.var 4)))
                 (pr (.var 0) (ms (.var 1) one) (.var 2) (.var 3)))
            (.eq (dg (.var 0) (.var 1) (.var 2) (ap (.var 0) (.var 1) (.var 3) (.var 4)))
                 (dg (.var 0) (ms (.var 1) one) (.var 2) (.var 3)))))
-- context s,x,p,r
def newRowsOpen : ATG.BinaryPVOpenInduction.OpenFormula 4:=
  .imp (.not (.eq (.var 1) z))
    (.imp (.le (succ (.var 2)) (qt (.var 0) (ms (.var 1) one)))
      (.imp (.le (succ (.var 3)) (qt (.var 0) one))
        (.and (.eq (pr (.var 0) (.var 1) (len (ms (.var 1) one)) (ap (.var 0) (.var 1) (.var 2) (.var 3)))
                   (.var 2))
              (.eq (dg (.var 0) (.var 1) (len (ms (.var 1) one)) (ap (.var 0) (.var 1) (.var 2) (.var 3)))
                   (.var 3)))))


theorem literal_radix_are_open :
  embedOpen baseBoundOpen=baseBoundF ∧
  embedOpen baseStrictOpen=baseStrictF ∧
  embedOpen baseEmptyOpen=baseEmptyF ∧
  embedOpen halfGuardOpen=halfGuardF ∧
  embedOpen splitIndexOpen=splitIndexF ∧
  embedOpen rowBoundOpen=rowBoundF ∧
  embedOpen outerBoundOpen=outerBoundF ∧
  embedOpen oldRowsOpen=oldRowsF ∧
  embedOpen newRowsOpen=newRowsF := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms literal_radix_are_open
-- Source-local first-order hypotheses are the literal OPEN formulas.
-- Universally quantified over their finite contexts (not hidden axioms).
structure LiteralRadixLaws (M:Structure) : Prop where
  baseBound : ∀ e:Env M 2,Holds M e baseBoundF
  baseStrict : ∀ e:Env M 1,Holds M e baseStrictF
  baseEmpty : ∀ e:Env M 1,Holds M e baseEmptyF
  halfGuard : ∀ e:Env M 2,Holds M e halfGuardF
  splitIndex : ∀ e:Env M 2,Holds M e splitIndexF
  rowBound : ∀ e:Env M 4,Holds M e rowBoundF
  outerBound : ∀ e:Env M 5,Holds M e outerBoundF
  oldRows : ∀ e:Env M 5,Holds M e oldRowsF
  newRows : ∀ e:Env M 4,Holds M e newRowsF

theorem half_value' (M:Structure){n:Nat}(a:Term n)(e:Env M n):
  value M (ms a one) e=halfM M (value M a e):=by
  rw [halfM,D2554.Literal.half_value,D2554.Literal.half_value]
  rfl

theorem append_value (M:Structure){n:Nat}(s x p r:Term n)(e:Env M n):
    value M (ap s x p r) e=
      appendM M (value M s e) (halfM M (value M x e)) (value M p e) (value M r e):=by
  rw [ap,aTerm,value_subst]
  unfold appendM envSub
  congr 1;funext i
  cases i using Fin.cases with
  | zero=>rfl
  | succ i=>cases i using Fin.cases with
    | zero=>exact half_value' _ _ _
    | succ i=>cases i using Fin.cases with
      | zero=>rfl
      | succ i=>rw [Fin.eq_zero i];rfl

theorem literal_to_semantic (M:Structure)(h:LiteralRadixLaws M):RadixLaws M:=by
  constructor
  · intro s x;have e:=h.baseBound ![s,x]
    simpa only [baseBoundF,Holds,qt,quota_value,zero_value] using e
  · intro s;have e:=h.baseStrict (fun _=>s)
    simpa only [baseStrictF,Holds,qt,quota_value,suc_value,zero_value] using e
  · intro j;have e:=h.baseEmpty (fun _=>j)
    simpa only [baseEmptyF,Holds,suc_value,len_value,zero_value] using e
  · intro x t;have e:=h.halfGuard ![x,t]
    simpa only [halfGuardF,Holds,len_value,half_value'] using e
  · intro x j;have e:=h.splitIndex ![x,j]
    simpa only [splitIndexF,Holds,len_value,half_value',zero_value,suc_value] using e
  · intro s x p r;have e:=h.rowBound ![s,x,p,r]
    simpa only [rowBoundF,Holds,qt,quota_value,suc_value,half_value',zero_value,one_value,append_value] using e
  · intro s x t p r;have e:=h.outerBound ![s,x,t,p,r]
    simpa only [outerBoundF,Holds,qt,quota_value,suc_value,half_value',zero_value,one_value,len_value,append_value] using e
  · intro s x j p r;have e:=h.oldRows ![s,x,j,p,r]
    simpa only [oldRowsF,Holds,pr,dg,prior_value,digit_value,suc_value,half_value',zero_value,len_value,append_value] using e
  · intro s x p r;have e:=h.newRows ![s,x,p,r]
    simpa only [newRowsF,Holds,qt,pr,dg,quota_value,prior_value,digit_value,suc_value,half_value',zero_value,one_value,len_value,append_value] using e

theorem semantic_to_literal (M:Structure)(h:RadixLaws M):LiteralRadixLaws M:=by
  constructor
  · intro e;simpa only [baseBoundF,Holds,qt,quota_value,zero_value,value] using h.baseBound (e 0) (e 1)
  · intro e;simpa only [baseStrictF,Holds,qt,quota_value,suc_value,zero_value,value] using h.baseStrict (e 0)
  · intro e;simpa only [baseEmptyF,Holds,suc_value,len_value,zero_value,value] using h.baseEmpty (e 0)
  · intro e;simpa only [halfGuardF,Holds,len_value,half_value',value] using h.halfGuard (e 0) (e 1)
  · intro e;simpa only [splitIndexF,Holds,len_value,half_value',zero_value,suc_value,value] using h.splitIndex (e 0) (e 1)
  · intro e;simpa only [rowBoundF,Holds,qt,quota_value,suc_value,half_value',zero_value,one_value,append_value,value] using
      h.rowBound (e 0) (e 1) (e 2) (e 3)
  · intro e;simpa only [outerBoundF,Holds,qt,quota_value,suc_value,half_value',zero_value,one_value,len_value,append_value,value] using
      h.outerBound (e 0) (e 1) (e 2) (e 3) (e 4)
  · intro e;simpa only [oldRowsF,Holds,pr,dg,prior_value,digit_value,suc_value,half_value',zero_value,len_value,append_value,value] using
      h.oldRows (e 0) (e 1) (e 2) (e 3) (e 4)
  · intro e;simpa only [newRowsF,Holds,qt,pr,dg,quota_value,prior_value,digit_value,suc_value,half_value',zero_value,one_value,len_value,append_value,value] using
      h.newRow (e 0) (e 1) (e 2) (e 3)

theorem standard_literal_laws:LiteralRadixLaws standardStructure:=semantic_to_literal _ standard_radix_laws
#print axioms standard_literal_laws
#print axioms literal_to_semantic
end
end D2602
