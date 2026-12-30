import ClauseWriter
namespace G2452
open ATG.PaperII ATG.PaperII.LocalTruthTable2445 ATG.PaperII.LocalTableau2445
open ATG.PaperII.FormedLiteral2445 ATG.PaperII.FormedConcat2445
open ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVSelect ATG.NativeSharpCode2428
open G2436
noncomputable section

/-- Physical clause serializer consumes actual formed field selectors
for a fixed finite local rule. Its semantic equations are per-field,
not a hypothesis of an arbitrary CNF compiler. -/
structure SelectorFamily (n k : Nat) where
 dClock : Term n
 fClock : Term n
 tClock : Term n
 P : ∀ x : Args n, LocalProgram (evalTerm dClock x).size (evalTerm fClock x).size k
 initPort : Term (n+1)
 initBit : Bool→Term (n+1)
 port : Fin k→Term (n+1)
 localBit : (Fin k→Bool)→Term (n+1)
 acceptAddr : Term n
 initPort_exact : ∀ x j,evalTerm initPort (push j.val x)=((P x).initPort j).val
 initBit_exact : ∀ x j b,decide (evalTerm (initBit b) (push j.val x)≠0)=(P x).initBit j b
 port_exact : ∀ x j r,evalTerm (port r) (push j.val x)=((P x).ports j r).val
 localBit_exact : ∀ x j b,decide (evalTerm (localBit b) (push j.val x)≠0)=(P x).localBit j b
 acceptAddr_exact : ∀ x,evalTerm acceptAddr x=(P x).accept.val

namespace SelectorFamily
def NClock (S : SelectorFamily n k) : Term n :=
 addClock (addClock S.dClock one) (mulClock (addClock S.tClock one) S.fClock)

theorem NClock_exact (S : SelectorFamily n k) (x : Args n) :
 (evalTerm S.NClock x).size=countVars (evalTerm S.dClock x).size (evalTerm S.fClock x).size (evalTerm S.tClock x).size := by
 unfold NClock countVars
 rw [addClock_exact,addClock_exact,mulClock_exact,addClock_exact]
 have h:(evalTerm (one:Term n) x).size=1:=Nat.size_one
 rw [h]

def baseName (S : SelectorFamily n k) : Term n :=succ (len S.dClock)
theorem baseName_exact (S : SelectorFamily n k) (x : Args n) :
 evalTerm S.baseName x=(evalTerm S.dClock x).size+1 := rfl

/-- Initialization row clause sequence, guarded outside the field clock. -/
def initTemplates (S : SelectorFamily n k) : List (List (Term (n+1) × Term (n+1))) :=
 ruleTemplates (add (liftTerm S.baseName) (.var 0))
   (fun _ : Fin 1=>S.initPort) (fun b=>S.initBit (b 0))
def initField (S : SelectorFamily n k) : Term (n+1) :=
 chooseT (ltT (.var 0) (len (liftTerm S.fClock)))
   (clausesTerm (liftTerm S.NClock) S.initTemplates) (constWord [])

def initRow (S : SelectorFamily n k) (x : Args n) (j : Nat) : CNF :=
 if h:j<(evalTerm S.fClock x).size then
   ruleCNF (rowAddr (d:=(evalTerm S.dClock x).size) (T:=(evalTerm S.tClock x).size) 0 ⟨j,h⟩)
      (fun _ : Fin 1=>inputAddr (F:=(evalTerm S.fClock x).size) (T:=(evalTerm S.tClock x).size)
       ((S.P x).initPort ⟨j,h⟩))
      (fun b=>(S.P x).initBit ⟨j,h⟩ (b 0))
 else []

theorem initField_exact (S : SelectorFamily n k) (x : Args n) (j : Nat) :
 evalTerm S.initField (push j x)=markNum (encodeClauses (S.initRow x j)) := by
 rw [initField,chooseTerm_exact,lt_exact]
 change (if boolNum (j<(evalTerm (liftTerm S.fClock) (push j x)).size)=0 then _ else _)=_
 rw [lift_exact,initRow]
 by_cases hj:j<(evalTerm S.fClock x).size
 · rw [(boolNum_true _).mpr hj,if_neg (by decide),dif_pos hj]
   unfold initTemplates
   apply ruleWriter_exact
   · change evalTerm (liftTerm S.baseName) (push j x)+j=_
     rw [lift_exact,baseName_exact]
     simp [rowAddr]
   · intro r
     exact S.initPort_exact x ⟨j,hj⟩
   · intro v
     exact S.initBit_exact x ⟨j,hj⟩ (v 0)
   · rw [lift_exact,NClock_exact]
 · rw [(boolNum_false _).mpr hj,if_pos rfl,dif_neg hj]
   rfl

/-- Insert a dummy time coordinate behind the field coordinate. -/
def insertTime {n} (t : Term (n+1)) : Term (n+2) :=
 substTerm (Fin.cases (.var 0) (fun j=>.var j.succ.succ)) t
theorem insertTime_exact {n} (t : Term (n+1)) (x : Args n) (u j : Nat) :
 evalTerm (insertTime t) (push j (push u x))=evalTerm t (push j x) := by
 rw [insertTime,G2436.eval_subst]
 congr 1
 funext q
 cases q using Fin.cases <;>rfl

def nextName (S : SelectorFamily n k) : Term (n+2) :=
 add (add (liftTerm (liftTerm S.baseName))
   (mul (succ (.var 1)) (len (liftTerm (liftTerm S.fClock))))) (.var 0)
def oldName (S : SelectorFamily n k) (r : Fin k) : Term (n+2) :=
 add (add (liftTerm (liftTerm S.baseName))
   (mul (.var 1) (len (liftTerm (liftTerm S.fClock))))) (insertTime (S.port r))
def timeTemplates (S : SelectorFamily n k) : List (List (Term (n+2) × Term (n+2))) :=
 ruleTemplates S.nextName S.oldName (fun b=>insertTime (S.localBit b))
def timeField (S : SelectorFamily n k) : Term (n+2) :=
 chooseT (andT (ltT (.var 0) (len (liftTerm (liftTerm S.fClock))))
       (ltT (.var 1) (len (liftTerm (liftTerm S.tClock)))))
   (clausesTerm (liftTerm (liftTerm S.NClock)) S.timeTemplates) (constWord [])

def timeRow (S : SelectorFamily n k) (x : Args n) (u j : Nat) : CNF :=
 if hu:u<(evalTerm S.tClock x).size then
 if hj:j<(evalTerm S.fClock x).size then
   ruleCNF (rowAddr (d:=(evalTerm S.dClock x).size) (T:=(evalTerm S.tClock x).size)
       (⟨u,hu⟩ : Fin (evalTerm S.tClock x).size).succ ⟨j,hj⟩)
      (fun r=>rowAddr (d:=(evalTerm S.dClock x).size) (T:=(evalTerm S.tClock x).size)
        (⟨u,hu⟩ : Fin (evalTerm S.tClock x).size).castSucc ((S.P x).ports ⟨j,hj⟩ r))
      ((S.P x).localBit ⟨j,hj⟩)
 else [] else []

theorem timeField_exact (S : SelectorFamily n k) (x : Args n) (u j : Nat) :
 evalTerm S.timeField (push j (push u x))=markNum (encodeClauses (S.timeRow x u j)) := by
 rw [timeField,chooseTerm_exact,andTerm_exact _ _ _
        (j<(evalTerm S.fClock x).size) (u<(evalTerm S.tClock x).size)]
 · rw [timeRow]
   by_cases hu:u<(evalTerm S.tClock x).size <;> by_cases hj:j<(evalTerm S.fClock x).size
   · rw [dif_pos hu,dif_pos hj,(boolNum_true _).mpr ⟨hj,hu⟩,if_neg (by decide)]
     unfold timeTemplates
     apply ruleWriter_exact
     · change evalTerm (liftTerm (liftTerm S.baseName)) _ + (u+1)*(evalTerm (liftTerm (liftTerm S.fClock)) _).size+j=_
       rw [lift_exact,lift_exact,lift_exact,lift_exact,baseName_exact]
       rfl
     · intro r
       change evalTerm (liftTerm (liftTerm S.baseName)) _ + u*(evalTerm (liftTerm (liftTerm S.fClock)) _).size+
         evalTerm (insertTime (S.port r)) _=_
       rw [lift_exact,lift_exact,lift_exact,lift_exact,baseName_exact,insertTime_exact,S.port_exact x ⟨j,hj⟩]
       rfl
     · intro b
       rw [insertTime_exact,S.localBit_exact x ⟨j,hj⟩]
     · rw [lift_exact,lift_exact,NClock_exact]
   · rw [dif_pos hu,dif_neg hj,(boolNum_false _).mpr (fun h=>hj h.1),if_pos rfl];rfl
   · rw [dif_neg hu,(boolNum_false _).mpr (fun h=>hu h.2),if_pos rfl];rfl
   · rw [dif_neg hu,(boolNum_false _).mpr (fun h=>hu h.2),if_pos rfl];rfl
 · rw [lt_exact]
   change boolNum (j<(evalTerm (liftTerm (liftTerm S.fClock)) (push j (push u x))).size)=_
   rw [lift_exact,lift_exact]
 · rw [lt_exact]
   change boolNum (u<(evalTerm (liftTerm (liftTerm S.tClock)) (push j (push u x))).size)=_
   rw [lift_exact,lift_exact]

end SelectorFamily
#print axioms SelectorFamily.initField_exact
#print axioms SelectorFamily.timeField_exact
end
end G2452
