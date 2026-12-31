import Signed3494
namespace G3494
open G3478 G3446 G3462 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.PrefixVerifier PaperI.NativeFormula
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.PaperII.BinarySharpSAT1071
set_option maxHeartbeats 3000000

-- After witnesses t,q,b,n,Z,K,a are bound, number slots n,b,q,t,d;
-- string slots a,K,Z,w,F,E. This matrix has only bounded old quantifiers.
def rNum : Nat→NTerm:=fun i=>if i=0 then .var 2 else if i=1 then .var 1 else if i=2 then .var 0 else .var 3
def rStr : Nat→Nat:=fun i=>if i=0 then 5 else if i=1 then 2 else 4
def cNum : Nat→NTerm:=fun i=>if i=0 then .add (.var 0) (PaperI.PrefixAcquire.C 2) else if i=1 then .var 3 else .var 4
def valA : Formula:=subBound (fun _=>.zero) (fun i=>if i=0 then 4 else 0) ordinaryRawVerifierFormula
def valW : Formula:=subBound (fun _=>.zero) (fun i=>if i=0 then 4 else 3) ordinaryRawVerifierFormula
def signedMatrix : Formula:=
  .and (subBound cNum (fun _=>1) clockFormula)
    (.or (.and (subBound rNum rStr (PaperI.TerminalFormula.firstRecord true)) valA)
      (.and (subBound rNum rStr (PaperI.TerminalFormula.firstRecord false)) (.not valW)))

def nRec (M:Model)(d t q b n:M.Num)(ν:NEnv M):NEnv M:=push n (push b (push q (push t (push d ν))))
def sRec (M:Model)(E F w Z K a:M.Str)(ss:SEnv M):SEnv M:=push a (push K (push Z (push w (push F (push E ss)))))

theorem signedMatrix_exact (M:Model)(d t q b n:M.Num)(E F w Z K a:M.Str)(ν:NEnv M)(ss:SEnv M):
    Eval M (nRec M d t q b n ν) (sRec M E F w Z K a ss) signedMatrix↔
    Eval M (clockNums M n t d) (fun _=>K) clockFormula ∧
      ((Eval M (terminalNums M q b n t) (terminalStrings M E F Z) (PaperI.TerminalFormula.firstRecord true)∧actualVal M F a)∨
       (Eval M (terminalNums M q b n t) (terminalStrings M E F Z) (PaperI.TerminalFormula.firstRecord false)∧¬actualVal M F w)):=by
  let ns:=nRec M d t q b n ν
  let ls:=sRec M E F w Z K a ss
  change Eval M ns ls signedMatrix↔_
  have hrn:subNEnv M ns ls rNum=terminalNums M q b n t:=by
    funext i;unfold rNum terminalNums
    by_cases h0:i=0
    · simp [subNEnv,evalTerm,nRec,ns,push,h0]
    · by_cases h1:i=1
      · simp [subNEnv,evalTerm,nRec,ns,push,h0,h1]
      · by_cases h2:i=2 <;> simp [subNEnv,evalTerm,nRec,ns,push,h0,h1,h2]
  have hrs:subSEnv M ls rStr=terminalStrings M E F Z:=by
    funext i;unfold rStr terminalStrings
    by_cases h0:i=0
    · simp [subSEnv,sRec,ls,push,h0]
    · by_cases h1:i=1 <;> simp [subSEnv,sRec,ls,push,h0,h1]
  have hcn:subNEnv M ns ls cNum=clockNums M n t d:=by
    funext i;unfold cNum clockNums
    by_cases h0:i=0
    · simp [subNEnv,evalTerm,nRec,ns,push,h0,ATGPaperIIIModEntail.evalNatTerm_generic];rfl
    · by_cases h1:i=1 <;> simp [subNEnv,evalTerm,nRec,ns,push,h0,h1]
  have hcs:subSEnv M ls (fun _=>1)=(fun _=>K):=rfl
  have hvs:subSEnv M ls (fun i=>if i=0 then 4 else 0)=rawInputs M F a:=by
    funext i;by_cases h0:i=0 <;> simp [subSEnv,sRec,ls,push,rawInputs,h0]
  have hws:subSEnv M ls (fun i=>if i=0 then 4 else 3)=rawInputs M F w:=by
    funext i;by_cases h0:i=0 <;> simp [subSEnv,sRec,ls,push,rawInputs,h0]
  simp only [signedMatrix,valA,valW,Eval,eval_subBound,hrn,hrs,hcn,hcs,hvs,hws,actualVal]
  rfl

def matrixFull:FullFormula:=
  .someN (.someN (.someN (.someN (.someS (.someS (.someS (.bounded signedMatrix)))))))

theorem matrixFull_exact (M:Model)(d:M.Num)(E F w:M.Str)(ν:NEnv M)(ss:SEnv M):
    FullFormula.Holds M (push d ν) (push w (push F (push E ss))) matrixFull↔ClockedReply M E F w d:=by
  unfold matrixFull ClockedReply
  simp only [FullFormula.Holds]
  change (∃t q b n:M.Num,∃Z K a:M.Str,
    Eval M (nRec M d t q b n ν) (sRec M E F w Z K a ss) signedMatrix)↔_
  constructor
  · rintro ⟨t,q,b,n,Z,K,a,h⟩
    rcases (signedMatrix_exact M d t q b n E F w Z K a ν ss).mp h with ⟨hc,⟨ht,hv⟩|⟨ht,hn⟩⟩
    · exact Or.inl ⟨⟨t,q,b,n,Z,K,ht,hc⟩,⟨a,hv⟩⟩
    · exact Or.inr ⟨⟨t,q,b,n,Z,K,ht,hc⟩,hn⟩
  · rintro (⟨⟨t,q,b,n,Z,K,ht,hc⟩,a,hv⟩|⟨⟨t,q,b,n,Z,K,ht,hc⟩,hn⟩)
    · exact ⟨t,q,b,n,Z,K,a,(signedMatrix_exact M d t q b n E F w Z K a ν ss).mpr ⟨hc,Or.inl ⟨ht,hv⟩⟩⟩
    · exact ⟨t,q,b,n,Z,K,F,(signedMatrix_exact M d t q b n E F w Z K F ν ss).mpr ⟨hc,Or.inr ⟨ht,hn⟩⟩⟩

def MatrixD:FullFormula:=
  .someS (.someN (.and (.bounded (.le .one (.var 0))) (.and validDecCodeFull
    (.allS (.implies (.bounded markedFormula)
      (.allS (.implies (.bounded (.le (.length 0) (.add (.length 1) .one))) matrixFull)))))))

theorem matrix_D_exact (M:Model)(HV:Satisfies M V0.Axiom)(n:NEnv M)(s:SEnv M):
    FullFormula.Holds M n s MatrixD↔SignedI M:=by
  simp only [MatrixD,SignedI,FullFormula.Holds,validDecCodeFull_semI,markedFormula_semI M HV,
    matrixFull_exact,Eval,evalTerm,push,ATGPaperIIIV0Arith.suc]

def BinaryMatrixD:Form 0:=closed MatrixD

theorem binary_matrix_equiv {P:Structure}{M:Model}(B:Bridge P M)(S:SharpContext B)
    (O:TraceOrder M)(HV:Satisfies M V0.Axiom):
    ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryMatrixD↔ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec:=by
  unfold BinaryMatrixD BinaryTDec closed
  rw [compile_exact B,compile_exact B,matrix_D_exact _ HV,OrdinaryTDecFormula_sem _ HV]
  exact ⟨signed_D B S O HV,D_signed M⟩

#print axioms signedMatrix_exact
#print axioms matrixFull_exact
#print axioms matrix_D_exact
#print axioms binary_matrix_equiv
end G3494
