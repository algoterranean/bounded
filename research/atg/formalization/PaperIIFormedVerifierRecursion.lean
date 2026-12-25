import PaperIIFormedVerifierTransition
import PaperIINativeNamesAssembly
import GrammarVPVFormedField
/-! A formed unary-state recursion for the literal binary-buffered
SAT parser. The unary state is bounded by 140 times the marked
assignment length, not by an exponential table. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.FormedVerifierRecursion
open PaperI.Native ATG.PaperII.LiteralVerifier ATG.PaperII.FormedVerifierStep
open ATG.PaperII.FormedVerifierTransition ATG.PaperII.OldBoundedCompiler
open ATG.PaperII.MarkedTypedBridge ATG.PaperII.NativeNamesAssembly
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormedPower ATG.GrammarVPVBoundedCompiler ATG.GrammarVPVFormedField
open ATG.GrammarVPVAxiomSchemas ATG.NonstandardStrings
open ATG.GrammarVPVNamed ATG.GrammarVPVLanguage ATG.GrammarRecords
noncomputable section
abbrev Bits := PaperI.Native.Bits
abbrev Arg := prepend VCtx
abbrev Step := StepCtx Arg
abbrev Bit := prepend Step
abbrev Cand := prepend Bit

def args (a F : Bits) : Env Arg := extend a.length (![markedStr F,markedStr a]:Env VCtx)

def constB {k : Nat} {ctx : Fin k→Ty} : Nat→Base ctx
  | 0=>.zero
  | n+1=>.add .one (constB n)

theorem constB_eval {k : Nat} {ctx : Fin k→Ty} (n:Nat) (x:Env ctx) :
    (constB n).op.run x=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [constB,Base.op,badd,ih]; change 1+n=n+1; omega

def initCode : Code 3 Arg .str :=
  .comp (.equal (.var 1) zT) (constB 7)

def capStep : Base Step := .mul (constB 140) (.sizeVar 4)
def binding : Binding Cand where
  num j:=.sizeVar (if j=0 then 2 else if j=1 then 0 else if j=2 then 4 else 3)
  str j:=if j=0 then 5 else 6
  strType j:=by by_cases h:j=0 <;> simp [h] <;> rfl

def nextBody : BFormula Bit :=
  .ex (shiftBase capStep) (.and (.atom (clt (.var 1) (.var 0))) (translate binding stepFormula))

def stepCode : Code 5 Step .str := .comp (compile nextBody) capStep

def recCode : Code 4 (prepend Arg) .str :=
  .recursion initCode stepCode (.mul (constB 140) (.sizeVar 3))

def run (a F : Bits) (i : Nat) : Str := (realizeCode recCode).run (extend i (args a F))

theorem init_len (a F : Bits) :
    ((realizeCode initCode).run (args a F)).val.length=index (initialB a) := by
  apply canonical_prefix_length
  intro z
  rw [show rawBit z ((realizeCode initCode).run (args a F)).val ↔
    z<(constB 7).op.run (args a F) ∧ a.length=0 by
      rw [show (realizeCode initCode).run (args a F) =
        (comp (predicate (realizeMatrix (.equal (.var 1) zT))) (constB 7).op).run (args a F) by rfl,eq537]
      rfl,constB_eval]
  cases a <;> simp [initialB,initialS,index,bitNat]

theorem num_binding (a F : Bits) (prev : Str) (i z k : Nat) :
    oldNum binding (extend k (extend z (extendSort Ty.str prev (extend i (args a F)))))=
      stepEnv prev.val.length k a.length i := by
  funext j
  by_cases h0:j=0 <;> by_cases h1:j=1 <;> by_cases h2:j=2 <;>
    simp [oldNum,binding,stepEnv,h0,h1,h2] <;> rfl

theorem str_binding (a F : Bits) (prev : Str) (i z k : Nat) :
    oldStr binding (extend k (extend z (extendSort Ty.str prev (extend i (args a F)))))=stepStrings F a := by
  funext j
  change (stringVal binding (extend k (extend z (extendSort Ty.str prev (extend i (args a F))))) j).val=_
  by_cases h:j=0
  · subst j
    rw [ATG.PaperII.FormedTerminalNames.stringVal_at _ _ _ 5 rfl rfl]
    rfl
  · rw [ATG.PaperII.FormedTerminalNames.stringVal_at _ _ _ 6 (by simp [binding,h]) rfl]
    simp [stepStrings,h]
    rfl

theorem cap_step_value (a F : Bits) (prev : Str) (i : Nat) :
    capStep.op.run (extendSort Ty.str prev (extend i (args a F)))=N a := by
  unfold capStep
  simp only [Base.op,bmul,constB_eval]
  change 140*(mark a).length=N a
  simp [N,mark]

theorem next_bit (a F : Bits) (prev : Str) (b : B) (i z : Nat)
    (hb:bb a b) (hp:prev.val.length=index b) :
    rawBit z ((realizeCode stepCode).run (extendSort Ty.str prev (extend i (args a F)))).val ↔
      z < index (readBit a b ((mark F).getD i false)) := by
  change rawBit z ((comp (predicate (realizeMatrix (compile nextBody))) capStep.op).run
    (extendSort Ty.str prev (extend i (args a F)))).val ↔ _
  rw [eq537,cap_step_value]
  unfold predicate
  rw [compile_correct]
  change (z<N a ∧ ∃ k<(shiftBase capStep).op.run (extend z (extendSort Ty.str prev (extend i (args a F)))),
    satisfies _ (realizeMatrix (clt (ctx:=Cand) (.var 1) (.var 0))) ∧ _) ↔ _
  simp only [shiftBase_value,cap_step_value,sat_lt,translate_exact,num_binding,str_binding]
  change (z<N a ∧ ∃ k<N a,z<k ∧ ATG.TwoSorted.Eval PaperI.NativeFormula.listModel
    (stepEnv prev.val.length k a.length i) (stepStrings F a) stepFormula) ↔ _
  rw [hp]
  simp only [step_formula_actual a F b i _ hb]
  have hc:=index_bound a _ (read_bound a b ((mark F).getD i false) hb)
  constructor
  · rintro ⟨_,k,_,hz,rfl⟩
    exact hz
  · intro hz
    exact ⟨by omega,_,hc,hz,rfl⟩

#print axioms constB_eval
#print axioms init_len
#print axioms num_binding
#print axioms str_binding
#print axioms cap_step_value
#print axioms next_bit
end
end ATG.PaperII.FormedVerifierRecursion
