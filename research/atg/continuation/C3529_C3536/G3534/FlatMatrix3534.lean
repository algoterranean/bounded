import NormalizeTrue3534

namespace G3510
open G3446 G3494 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.ActualDecisionSyntax PaperI.RankFormula PaperI.OrdinaryVerifier
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar
open ATG.PaperII.BinarySharpSAT1071 ATGPaperIIIV0Arith
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

-- All original legality witnesses move to the leading existentials.
-- Final numeric slots n,b,q,t,b0,q0,d; strings a,K,Z,w,F,R,E.
def flatMatrix:Formula:=
  .and (.le .one (.var 6))
    (.and (subBound (fun i=>if i=0 then .var 5 else .var 4) (fun i=>if i=0 then 6 else 5)
      (staticFormula .decision))
      (.implies (.and (subBound (fun _=>.zero) (fun _=>4) markedFormula)
        (.le (.length 3) (.add (.length 4) .one)))
        (subBound (fun i=>if i<4 then .var i else .var 6) (fun i=>if i<5 then i else 6) signedMatrix)))

def flatN (M:Model)(d q0 b0 t q b n:M.Num)(ν:NEnv M):NEnv M:=
  push n (push b (push q (push t (push b0 (push q0 (push d ν))))))
def flatS (M:Model)(E R F w Z K a:M.Str)(ss:SEnv M):SEnv M:=
  push a (push K (push Z (push w (push F (push R (push E ss))))))

theorem flatMatrix_exact (M:Model)(HV:Satisfies M V0.Axiom)
    (d q0 b0 t q b n:M.Num)(E R F w Z K a:M.Str)(ν:NEnv M)(ss:SEnv M):
    Eval M (flatN M d q0 b0 t q b n ν) (flatS M E R F w Z K a ss) flatMatrix↔
      M.le M.one d∧
      Eval M (fun i=>if i=0 then q0 else b0) (fun i=>if i=0 then E else R) (staticFormula .decision)∧
      (MarkedI M F∧M.le (M.length w) (suc M (M.length F))→
        Eval M (nRec M d t q b n (fun _=>d)) (sRec M E F w Z K a (fun _=>E)) signedMatrix):=by
  let nn:=flatN M d q0 b0 t q b n ν
  let ss':=flatS M E R F w Z K a ss
  change Eval M nn ss' flatMatrix↔_
  have hlN:subNEnv M nn ss' (fun i=>if i=0 then .var 5 else .var 4)=(fun i=>if i=0 then q0 else b0):=by
    funext i;by_cases hi:i=0 <;> simp [subNEnv,evalTerm,nn,flatN,push,hi]
  have hlS:subSEnv M ss' (fun i=>if i=0 then 6 else 5)=(fun i=>if i=0 then E else R):=by
    funext i;by_cases hi:i=0 <;> simp [subSEnv,ss',flatS,push,hi]
  have hmark:subSEnv M ss' (fun _=>4)=(fun _=>F):=rfl
  have hrN:subNEnv M nn ss' (fun i=>if i<4 then .var i else .var 6)=(nRec M d t q b n (fun _=>d)):=by
    funext i
    by_cases hi:i<5
    · interval_cases i <;> rfl
    · obtain ⟨j,rfl⟩:∃j,i=j+5:=⟨i-5,by omega⟩
      have hh:¬j+5<4:=by omega
      simp [subNEnv,evalTerm,nn,flatN,push,nRec,hh]
  have hrS:subSEnv M ss' (fun i=>if i<5 then i else 6)=(sRec M E F w Z K a (fun _=>E)):=by
    funext i
    by_cases hi:i<6
    · interval_cases i <;> rfl
    · obtain ⟨j,rfl⟩:∃j,i=j+6:=⟨i-6,by omega⟩
      have hh:¬j+6<5:=by omega
      simp [subSEnv,ss',flatS,push,sRec,hh]
  simp only [flatMatrix,Eval,eval_subBound,hlN,hlS,hmark,markedFormula_semI M HV,hrN,hrS]
  rfl
  
def FlatMatrixD:FullFormula:=
  .someS (.someN (.someN (.someN (.someS
    (.allS (.allS (.someN (.someN (.someN (.someN (.someS (.someS (.someS (.bounded flatMatrix))))))))))))))

theorem flat_D_exact (M:Model)(HV:Satisfies M V0.Axiom)(ν:NEnv M)(ss:SEnv M):
    FullFormula.Holds M ν ss FlatMatrixD↔SignedI M:=by
  unfold FlatMatrixD
  simp only [FullFormula.Holds]
  change (∃E:M.Str,∃d q0 b0:M.Num,∃R:M.Str,∀F w:M.Str,∃t q b n:M.Num,∃Z K a:M.Str,
    Eval M (flatN M d q0 b0 t q b n ν) (flatS M E R F w Z K a ss) flatMatrix)↔_
  constructor
  · rintro ⟨E,d,q0,b0,R,h⟩
    obtain ⟨t,q,b,n,Z,K,a,h0⟩:=h E E
    obtain ⟨hd,hl,_⟩:=(flatMatrix_exact M HV d q0 b0 t q b n E R E E Z K a ν ss).mp h0
    refine ⟨E,d,hd,⟨q0,b0,R,hl⟩,?_⟩
    intro F hm w hw
    obtain ⟨t,q,b,n,Z,K,a,h1⟩:=h F w
    have hr:=((flatMatrix_exact M HV d q0 b0 t q b n E R F w Z K a ν ss).mp h1).2.2 ⟨hm,hw⟩
    exact (matrixFull_exact M d E F w (fun _=>d) (fun _=>E)).mp ⟨t,q,b,n,Z,K,a,hr⟩
  · rintro ⟨E,d,hd,⟨q0,b0,R,hl⟩,h⟩
    refine ⟨E,d,q0,b0,R,?_⟩
    intro F w
    classical
    by_cases hg:MarkedI M F∧M.le (M.length w) (suc M (M.length F))
    · obtain ⟨t,q,b,n,Z,K,a,hr⟩:=(matrixFull_exact M d E F w (fun _=>d) (fun _=>E)).mpr (h F hg.1 w hg.2)
      exact ⟨t,q,b,n,Z,K,a,(flatMatrix_exact M HV d q0 b0 t q b n E R F w Z K a ν ss).mpr ⟨hd,hl,fun _=>hr⟩⟩
    · exact ⟨M.zero,M.zero,M.zero,M.zero,E,E,E,
        (flatMatrix_exact M HV d q0 b0 M.zero M.zero M.zero M.zero E R F w E E E ν ss).mpr
          ⟨hd,hl,fun hh=>(hg hh).elim⟩⟩

def NormalizedFlatD:Form 0:=closedNorm FlatMatrixD
theorem normalized_flat_D_equiv {P:Structure}(HU:UOpen P):
    ATG.BinaryPVFOL.Holds P Fin.elim0 NormalizedFlatD↔ATG.BinaryPVFOL.Holds P Fin.elim0 BinaryTDec:=by
  let H:=UOpen_smallFacts HU
  let HV:=canonical_V0 HU H
  rw [NormalizedFlatD,closedNorm_exact HU,literal_closed_exact P H,flat_D_exact _ HV,
    BinaryTDec,literal_closed_exact P H,OrdinaryTDecFormula_sem _ HV]
  exact ⟨true_open_signed_D HU H,D_signed _⟩

#print axioms flatMatrix_exact
#print axioms flat_D_exact
#print axioms normalized_flat_D_equiv
end
end G3510
