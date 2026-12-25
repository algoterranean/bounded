import PaperIMFVNamedForward
import PaperIOrdinaryVerifier

/-! Literal ordinary terminal formula-value language, with domain exactly
valid MFV inputs and positivity exactly existence of a represented full
evaluation array whose root is true. The genuine existing native
terminal and clock formulas are reused without modification. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.ActualDecisionSyntax PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 1800000

def ValidMFVI (M : Model) (V : M.Str) : Prop :=
  Eval M (fun _=>M.zero) (fun _=>V) validMFVFormula

def mfvValidFull : FullFormula :=
  .bounded (subBound (fun _=>.zero) (fun _=>0) validMFVFormula)

def mfvPosFull : FullFormula :=
  .someS (.bounded (subBound (fun _=>.zero) (fun i=>if i=0 then 1 else 0) mfvPositiveFormula))

theorem mfvValidFull_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s mfvValidFull↔ValidMFVI M (s 0) := by
  unfold mfvValidFull ValidMFVI
  simp only [Holds,eval_subBound]
  rfl

theorem mfvPosFull_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s mfvPosFull↔PosMFV M (s 0) := by
  unfold mfvPosFull PosMFV
  simp only [Holds,eval_subBound]
  apply exists_congr
  intro Y
  have hn:subNEnv M n (push Y s) (fun _=>.zero)=(fun _=>M.zero) := by funext i;rfl
  have hs:subSEnv M (push Y s) (fun i=>if i=0 then 1 else 0)=(fun i=>if i=0 then s 0 else Y) := by
    funext i
    by_cases hi:i=0 <;> simp [subSEnv,Function.comp_def,push,hi]
  rw [hn,hs]

def MFVUDecI (M : Model) : Prop :=
  ∃ A : M.Str,ValidDecCodeI M A ∧
    ∀ V : M.Str,ValidMFVI M V→
      (TerminalI M true A V∧PosMFV M V)∨(TerminalI M false A V∧¬PosMFV M V)

def MFVUDec : FullFormula :=
  .someS (.and validDecCodeFull
    (.allS (.implies mfvValidFull
      (.or (.and (terminalFull true) mfvPosFull)
        (.and (terminalFull false) (.not mfvPosFull))))))

theorem MFVUDec_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s MFVUDec↔MFVUDecI M := by
  unfold MFVUDec MFVUDecI
  simp only [Holds,validDecCodeFull_semI,mfvValidFull_sem,terminalFull_semI,mfvPosFull_sem,push]

def MFVTDecI (M : Model) : Prop :=
  ∃ A : M.Str,∃ d : M.Num,M.le M.one d∧ValidDecCodeI M A∧
    ∀ V : M.Str,ValidMFVI M V→
      (ClockedTerminalI M true A V d∧PosMFV M V)∨(ClockedTerminalI M false A V d∧¬PosMFV M V)

def MFVTDec : FullFormula :=
  .someS (.someN (.and (.bounded (.le .one (.var 0))) (.and validDecCodeFull
    (.allS (.implies mfvValidFull
      (.or (.and (clockedTerminalFull true) mfvPosFull)
        (.and (clockedTerminalFull false) (.not mfvPosFull))))))))

theorem MFVTDec_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s MFVTDec↔MFVTDecI M := by
  unfold MFVTDec MFVTDecI
  simp only [Holds,validDecCodeFull_semI,mfvValidFull_sem,clockedTerminalFull_semI,mfvPosFull_sem,push,Eval,ATG.TwoSorted.evalTerm]

theorem MFVTDec_implies_UDec (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s MFVTDec→Holds M n s MFVUDec := by
  rw [MFVTDec_sem,MFVUDec_sem]
  rintro ⟨A,d,hd,hV,h⟩
  refine ⟨A,hV,?_⟩
  intro V hv
  rcases h V hv with ⟨⟨t,q,b,l,Z,W,hR,_⟩,hP⟩|⟨⟨t,q,b,l,Z,W,hR,_⟩,hP⟩
  · exact Or.inl ⟨⟨t,q,b,l,Z,hR⟩,hP⟩
  · exact Or.inr ⟨⟨t,q,b,l,Z,hR⟩,hP⟩

theorem MFVUDec_verdict (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s MFVUDec→∃ A : M.Str,∀ V : M.Str,ValidMFVI M V→
      ∃ v : Bool,PaperI.TerminalAmbient.Verdict M A V v ∧ (v=true↔PosMFV M V) := by
  rw [MFVUDec_sem]
  rintro ⟨A,hV,h⟩
  refine ⟨A,?_⟩
  intro V hv
  rcases h V hv with ⟨ht,hp⟩|⟨ht,hp⟩
  · exact ⟨true,(terminalI_verdictI M true A V).mp ht,by simp [hp]⟩
  · exact ⟨false,(terminalI_verdictI M false A V).mp ht,by simp [hp]⟩

#print axioms mfvValidFull_sem
#print axioms mfvPosFull_sem
#print axioms MFVUDec_sem
#print axioms MFVTDec_sem
#print axioms MFVTDec_implies_UDec
#print axioms MFVUDec_verdict
end
end PaperI.MFV
