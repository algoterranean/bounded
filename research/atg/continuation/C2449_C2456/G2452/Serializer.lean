import Layout
namespace G2452
open ATG.PaperII ATG.PaperII.LocalTruthTable2445 ATG.PaperII.LocalTableau2445
open ATG.PaperII.FormedLiteral2445 ATG.PaperII.FormedConcat2445
open ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVProof ATG.BinaryPVFOL G2436
noncomputable section
set_option maxHeartbeats 2000000

theorem encodeClauses_flatten (f : List CNF) :
 (f.map encodeClauses).flatten=encodeClauses f.flatten := by
 induction f with
 | nil=>rfl
 | cons f fs ih=>simp [encodeClauses_append,ih]

theorem encodeRows (R : Nat→CNF) (i : Nat) :
 rowStream (fun j=>encodeClauses (R j)) i=encodeClauses (List.ofFn (fun j:Fin i=>R j.val)).flatten := by
 rw [rowStream_ofFn,←encodeClauses_flatten,List.map_ofFn]
 rfl

namespace SelectorFamily

def fieldBound (S : SelectorFamily n k) (r : Nat) : Term n :=
 mulClock (cClock (2^r))
 (addClock (cClock 6) (mulClock (cClock (r+1))
   (addClock (cClock 6) (mulClock (cClock 3) S.NClock))))

theorem fieldBound_exact (S : SelectorFamily n k) (r : Nat) (x : Args n) :
 (evalTerm (S.fieldBound r) x).size=
  2^r*(6+(r+1)*(6+3*countVars (evalTerm S.dClock x).size (evalTerm S.fClock x).size (evalTerm S.tClock x).size)) := by
 unfold fieldBound
 rw [mulClock_exact,cClock_exact,addClock_exact,cClock_exact,mulClock_exact,cClock_exact,
     addClock_exact,cClock_exact,mulClock_exact,cClock_exact,S.NClock_exact]

theorem initRow_bound (S : SelectorFamily n k) (x : Args n) (j : Nat) :
 (encodeClauses (S.initRow x j)).length≤(evalTerm (S.fieldBound 1) x).size := by
 rw [fieldBound_exact,initRow]
 split
 · exact ruleWriter_bound _ _ _
 · simp [encodeClauses]

theorem timeRow_bound (S : SelectorFamily n k) (x : Args n) (u j : Nat) :
 (encodeClauses (S.timeRow x u j)).length≤(evalTerm (S.fieldBound k) x).size := by
 rw [fieldBound_exact,timeRow]
 split
 · split
   · exact ruleWriter_bound _ _ _
   · simp [encodeClauses]
 · simp [encodeClauses]

def initBlock (S : SelectorFamily n k) : Term n :=
 concatTerm (.compose S.initField) S.fClock (S.fieldBound 1)

theorem initBlock_exact (S : SelectorFamily n k) (x : Args n) :
 evalTerm S.initBlock x=markNum (encodeClauses (initialCNF
   (T:=(evalTerm S.tClock x).size) (S.P x))) := by
 rw [initBlock,concatTerm_exact _ _ _ x (fun j=>encodeClauses (S.initRow x j))]
 · rw [encodeRows]
   congr 1
   unfold initialCNF
   congr 1
   congr 1
   congr 1
   funext j
   simp only [initRow,dif_pos j.isLt]
 · exact S.initField_exact x
 · exact S.initRow_bound x

def timeBlock (S : SelectorFamily n k) : Term (n+1) :=
 concatTerm (.compose S.timeField) (liftTerm S.fClock) (liftTerm (S.fieldBound k))

def timeCNFAt (S : SelectorFamily n k) (x : Args n) (u : Nat) : CNF :=
 if hu:u<(evalTerm S.tClock x).size then timeCNF (S.P x) ⟨u,hu⟩ else []

theorem timeBlock_exact (S : SelectorFamily n k) (x : Args n) (u : Nat) :
 evalTerm S.timeBlock (push u x)=markNum (encodeClauses (S.timeCNFAt x u)) := by
 rw [timeBlock,concatTerm_exact _ _ _ (push u x) (fun j=>encodeClauses (S.timeRow x u j))]
 · rw [lift_exact,encodeRows]
   congr 1
   unfold timeCNFAt
   by_cases hu:u<(evalTerm S.tClock x).size
   · rw [dif_pos hu]
     unfold timeCNF
     congr 1
     congr 1
     congr 1
     funext j
     simp only [timeRow,dif_pos hu,dif_pos j.isLt]
   · rw [dif_neg hu]
     simp only [timeRow,dif_neg hu]
     simp
 · exact S.timeField_exact x u
 · intro j
   rw [lift_exact]
   exact S.timeRow_bound x u j

theorem timeCNFAt_bound (S : SelectorFamily n k) (x : Args n) (u : Nat) :
 (encodeClauses (S.timeCNFAt x u)).length≤(evalTerm (mulClock S.fClock (S.fieldBound k)) x).size := by
 rw [mulClock_exact]
 have h:=rowStream_length (fun j=>encodeClauses (S.timeRow x u j))
   _ (S.timeRow_bound x u) (evalTerm S.fClock x).size
 rw [encodeRows] at h
 have he : (List.ofFn (fun j:Fin (evalTerm S.fClock x).size=>S.timeRow x u j.val)).flatten=S.timeCNFAt x u := by
   unfold timeCNFAt
   by_cases hu:u<(evalTerm S.tClock x).size
   · rw [dif_pos hu]
     unfold timeCNF
     congr 1
     congr 1
     congr 1
     funext j
     simp only [timeRow,dif_pos hu,dif_pos j.isLt]
   · rw [dif_neg hu]
     simp [timeRow,hu]
 rw [he] at h
 exact h

def allTime (S : SelectorFamily n k) : Term n :=
 concatTerm (.compose S.timeBlock) S.tClock (mulClock S.fClock (S.fieldBound k))

theorem allTime_exact (S : SelectorFamily n k) (x : Args n) :
 evalTerm S.allTime x=
   markNum (encodeClauses ((List.ofFn (timeCNF (S.P x) : Fin (evalTerm S.tClock x).size→CNF)).flatten)) := by
 rw [allTime,concatTerm_exact _ _ _ x (fun u=>encodeClauses (S.timeCNFAt x u))]
 · rw [encodeRows]
   congr 1
   congr 1
   congr 1
   congr 1
   funext u
   simp only [timeCNFAt,dif_pos u.isLt]
 · exact S.timeBlock_exact x
 · exact S.timeCNFAt_bound x

def chartClause (S : SelectorFamily n k) : Term n :=
 clauseTerm S.NClock [(z,one)]
def acceptName (S : SelectorFamily n k) : Term n :=
 add (add S.baseName (mul (len S.tClock) (len S.fClock))) S.acceptAddr
def acceptClause (S : SelectorFamily n k) : Term n :=
 clauseTerm S.NClock [(S.acceptName,one)]
def padName (S : SelectorFamily n k) : Term n := subTerm (len S.NClock) one
def paddingClause (S : SelectorFamily n k) : Term n :=
 clauseTerm S.NClock [(S.padName,one),(S.padName,z)]

theorem chartClause_exact (S : SelectorFamily n k) (x : Args n) :
 evalTerm S.chartClause x=markNum (encodeClause [⟨0,true⟩]) := by
 rw [chartClause,clauseTerm_exact]
 · rfl
 · intro l hl
   simp at hl
   rw [hl,S.NClock_exact]
   change 1≤countVars _ _ _
   unfold countVars
   omega

theorem acceptName_exact (S : SelectorFamily n k) (x : Args n) :
 evalTerm S.acceptName x = (rowAddr (d:=(evalTerm S.dClock x).size)
    (Fin.last (evalTerm S.tClock x).size) (S.P x).accept).val := by
 change evalTerm S.baseName x+(evalTerm S.tClock x).size*(evalTerm S.fClock x).size+
    evalTerm S.acceptAddr x=_
 rw [S.baseName_exact,S.acceptAddr_exact]
 rfl

theorem acceptClause_exact (S : SelectorFamily n k) (x : Args n) :
 evalTerm S.acceptClause x=markNum (encodeClause
  [⟨(rowAddr (d:=(evalTerm S.dClock x).size) (Fin.last (evalTerm S.tClock x).size) (S.P x).accept).val,true⟩]) := by
 rw [acceptClause,clauseTerm_exact]
 · simp only [List.map_cons,List.map_nil,evalLiteral,S.acceptName_exact]
   rfl
 · intro l hl
   simp at hl
   rw [hl,S.acceptName_exact,S.NClock_exact]
   exact (rowAddr (d:=(evalTerm S.dClock x).size) (Fin.last (evalTerm S.tClock x).size) (S.P x).accept).isLt

theorem padName_exact (S : SelectorFamily n k) (x : Args n) :
 evalTerm S.padName x=countVars (evalTerm S.dClock x).size (evalTerm S.fClock x).size (evalTerm S.tClock x).size-1 := by
 rw [padName,subTerm_exact]
 change (evalTerm S.NClock x).size-1=_
 rw [NClock_exact]

theorem paddingClause_exact (S : SelectorFamily n k) (x : Args n) :
 let N:=countVars (evalTerm S.dClock x).size (evalTerm S.fClock x).size (evalTerm S.tClock x).size
 evalTerm S.paddingClause x=markNum (encodeClause [⟨N-1,true⟩,⟨N-1,false⟩]) := by
 rw [paddingClause,clauseTerm_exact]
 · simp only [List.map_cons,List.map_nil,evalLiteral,S.padName_exact]
   rfl
 · intro l hl
   simp at hl
   rcases hl with rfl|rfl
   all_goals rw [S.padName_exact,S.NClock_exact]
   all_goals unfold countVars
   all_goals omega

/-- Actual historical raw CNF query: fixed chart, all init rows, all
successive local truth-table clauses, accept unit and highest-variable
tautology. A2438.markNum contributes the unique historical marker. -/
def queryTerm (S : SelectorFamily n k) : Term n :=
 appendT (appendT (appendT (appendT S.chartClause S.initBlock) S.allTime) S.acceptClause) S.paddingClause

theorem queryTerm_exact (S : SelectorFamily n k) (x : Args n) :
 evalTerm S.queryTerm x=markNum (encodeClauses (tableauCNF (S.P x) (evalTerm S.tClock x).size)) := by
 let N:=countVars (evalTerm S.dClock x).size (evalTerm S.fClock x).size (evalTerm S.tClock x).size
 let A:=encodeClause [⟨0,true⟩]
 let B:=encodeClauses (initialCNF (T:=(evalTerm S.tClock x).size) (S.P x))
 let C:=encodeClauses ((List.ofFn (timeCNF (S.P x) : Fin (evalTerm S.tClock x).size→CNF)).flatten)
 let D:=encodeClause [⟨(rowAddr (d:=(evalTerm S.dClock x).size) (Fin.last (evalTerm S.tClock x).size) (S.P x).accept).val,true⟩]
 let E:=encodeClause [⟨N-1,true⟩,⟨N-1,false⟩]
 have h1:=appendT_exact S.chartClause S.initBlock x A B (S.chartClause_exact x) (S.initBlock_exact x)
 have h2:=appendT_exact (appendT S.chartClause S.initBlock) S.allTime x (A++B) C h1 (S.allTime_exact x)
 have h3:=appendT_exact (appendT (appendT S.chartClause S.initBlock) S.allTime) S.acceptClause x (A++B++C) D h2 (S.acceptClause_exact x)
 have h4:=appendT_exact (appendT (appendT (appendT S.chartClause S.initBlock) S.allTime) S.acceptClause) S.paddingClause x (A++B++C++D) E h3 (S.paddingClause_exact x)
 change evalTerm S.queryTerm x=markNum _
 rw [queryTerm,h4]
 congr 1
 unfold tableauCNF
 simp only [encodeClauses_append]
 have hs : ∀ c : List Literal,encodeClauses [c]=encodeClause c := by intro c; simp [encodeClauses]
 rw [hs,hs,hs]
 rfl

end SelectorFamily
#print axioms SelectorFamily.initBlock_exact
#print axioms SelectorFamily.timeBlock_exact
#print axioms SelectorFamily.allTime_exact
#print axioms SelectorFamily.queryTerm_exact
end
end G2452
