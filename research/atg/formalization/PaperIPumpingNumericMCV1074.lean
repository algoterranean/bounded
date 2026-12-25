import PaperIPumpingNumericRead1074
import TV0ActualMCVP
import PaperIDFARect
namespace ATG.PaperIPumpingNumericCode1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIICNBareMask ATGPaperIIICNBareRecords ATGPaperIIICNBareLaws
open ATG.GuardedResourcePrograms PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def mcEval (M : Model) (s : SEnv M) (g cap c z x : M.Num) : Prop :=
  (M.bit (pairM M (suc M z) x) (s 1)∧∀ u,strict M u g→
    M.bit (pairM M (pairM M z u) x) (s 0)→NumericBit M s cap c (M.add (M.mul z g) u))∨
  (¬M.bit (pairM M (suc M z) x) (s 1)∧∃ u,strict M u g∧
    M.bit (pairM M (pairM M z u) x) (s 0)∧NumericBit M s cap c (M.add (M.mul z g) u))

def mcEvalF (g cap c z x : E) : P :=
  PaperI.NativeFormula.or
    (PaperI.NativeFormula.and (bit (pairE (succ z) x) 1)
      (all g fun u=>imp (lt u g) (imp (bit (pairE (pairE z u) x) 0) (numericBitF cap c (addr g z u)))))
    (PaperI.NativeFormula.and (PaperI.NativeFormula.not (bit (pairE (succ z) x) 1))
      (existsN g fun u=>PaperI.NativeFormula.and (lt u g) (PaperI.NativeFormula.and
        (bit (pairE (pairE z u) x) 0) (numericBitF cap c (addr g z u)))))

def mcRule : Formula :=
  (existsN (free 3) fun z=>existsN (free 2) fun x=>PaperI.NativeFormula.and (lt x (free 2))
    (PaperI.NativeFormula.and (eq (free 0) (addr (free 2) z x))
      (PaperI.NativeFormula.or (PaperI.NativeFormula.and (eq z zero) (bit x 2))
        (existsN (free 3) fun k=>PaperI.NativeFormula.and (eq (succ k) z)
          (mcEvalF (free 2) (free 4) (free 1) k x))))) 0

def mcParams (M : Model) (g d cap : M.Num) : NEnv M := push g (pairEnv d cap)

theorem mcRule_sem (M : Model) (s : SEnv M) (j c g d cap : M.Num) :
    RuleEval M mcRule (mcParams M g d cap) s j c↔
      ∃ z x,M.le z d∧strict M x g∧j=M.add (M.mul z g) x∧
        ((z=M.zero∧M.bit x (s 2))∨∃ k,M.le k d∧suc M k=z∧mcEval M s g cap c k x) := by
  simp only [RuleEval,mcRule,mcParams,mcEvalF,mcEval,numericBitF,NumericBit,existsN,all,imp,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,
    graphAt_eval,eq,lt,atRow,addr,bit,free,add,mul,succ,one,zero,pairE,pairT_model,
    lenBit,rem,qr,numeral,LenBitM,RemM,QRM,evalNatTerm_generic,nv,Eval,evalTerm,push,pairEnv,
    if_true,if_false,Nat.one_ne_zero,strict]
  constructor
  · rintro ⟨z,hz,x,_,hx,he,H⟩
    refine ⟨z,x,hz,hx,he,?_⟩
    rcases H with H|⟨k,hk,hK,H⟩
    · exact Or.inl H
    · refine Or.inr ⟨k,hk,hK,?_⟩
      rcases H with ⟨hG,hAll⟩|⟨hG,u,_,hu,hE,hB⟩
      · exact Or.inl ⟨hG,fun u hu hE=>hAll u hu.1 hu hE⟩
      · exact Or.inr ⟨hG,u,hu,hE,hB⟩
  · rintro ⟨z,x,hz,hx,he,H⟩
    refine ⟨z,hz,x,hx.1,hx,he,?_⟩
    rcases H with H|⟨k,hk,hK,H⟩
    · exact Or.inl H
    · refine Or.inr ⟨k,hk,hK,?_⟩
      rcases H with ⟨hG,hAll⟩|⟨hG,u,hu,hE,hB⟩
      · exact Or.inl ⟨hG,fun u _ hu hE=>hAll u hu hE⟩
      · exact Or.inr ⟨hG,u,hu.1,hu,hE,hB⟩

def mcProjectFormula : Formula :=
  (existsN (free 2) fun z=>existsN (free 1) fun x=>PaperI.NativeFormula.and (lt x (free 1))
    (PaperI.NativeFormula.and (eq (free 0) (pairE z x))
      (numericBitF (free 4) (free 3) (addr (free 1) z x)))) 0

theorem mcProject_sem (M : Model) (s : SEnv M) (a g d c cap : M.Num) :
    Eval M (push a (push g (push d (pairEnv c cap)))) s mcProjectFormula↔
    ∃ z x,M.le z d∧strict M x g∧a=pairM M z x∧NumericBit M s cap c (M.add (M.mul z g) x) := by
  simp only [mcProjectFormula,numericBitF,NumericBit,existsN,PaperI.NativeFormula.and,graphAt_eval,
    eq,lt,addr,free,add,mul,pairE,pairT_model,lenBit,rem,qr,numeral,LenBitM,RemM,QRM,
    PaperI.NativeFormula.or,zero,one,evalNatTerm_generic,nv,Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,strict]
  constructor
  · rintro ⟨z,hz,x,_,hx,he,hB⟩
    exact ⟨z,x,hz,hx,he,hB⟩
  · rintro ⟨z,x,hz,hx,he,hB⟩
    exact ⟨z,hz,x,hx.1,hx,he,hB⟩

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem mc_project (g d c cap : M.Num) :
    ∃ Y : M.Str,∀ z x,M.le z d→strict M x g→
      (M.bit (pairM M z x) Y↔NumericBit M s cap c (M.add (M.mul z g) x)) := by
  let B:=suc M (pairM M d g)
  obtain ⟨Y,_,hY⟩:=comprehension_of_satisfies M HV mcProjectFormula
    (push g (push d (pairEnv c cap))) s B
  refine ⟨Y,?_⟩
  intro z x hz hx
  have hb:strict M (pairM M z x) B:=(F.B11 _ _).mp (pairM_mono F HV s _ _ _ _ hz hx.1)
  rw [hY _ hb,mcProject_sem]
  constructor
  · rintro ⟨j,u,hj,hu,he,hB⟩
    obtain ⟨h1,h2⟩:=pairM_injective F HV s _ _ _ _ he
    subst j;subst u;exact hB
  · exact fun h=>⟨z,x,hz,hx,rfl,h⟩

#print axioms mcRule_sem
#print axioms mcProject_sem
#print axioms mc_project
end
end ATG.PaperIPumpingNumericCode1074
