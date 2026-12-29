import FormedStrictCook2454
import StrictAssembly
import BinaryPVSharpSearch1071
namespace ATG.PaperII.FormedStrictCook2454
open ATG.C2430 ATG.C2438 G2444
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVOpenInduction
open ATG.BinaryPVProof ATG.BinaryPVBaseAxioms ATG.BinaryPVSharpSearch1071
open ATG.BinaryPVCNCompiler (boolNum_true)
open ATG.PaperII.DynamicLCC ATG.PaperII.MarkedTypedBridge ATG.PaperII.BinaryCarrier1071
open ATG.PaperII.SourceModel ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel ATG.PaperII.PCMClockedChecker
open ATG.PaperII.NativeT2Assembly2446 ATG.SevenNativeTheory2423 ATG.PaperII.ExactSourceTransfer2434
open PaperI.Native PNP.Complexity
noncomputable section
set_option maxHeartbeats 1500000

/-- Even for the zero-parameter case, fit the physical Cook compiler's
    parameter context by inserting one unused dummy parameter. -/
def skipDummy {n:Nat}:Sub (n+1) (n+2) :=
  Fin.cases (.var 0) (fun j=>.var j.succ.succ)
def boundedTest {n:Nat}(t:Term n)(p:OpenFormula (n+1)):Term (n+2) :=
  substTerm skipDummy (testOpen (.and (.le (.var 0) (weaken t)) p))
def liftedBound {n:Nat}(t:Term n):Term (n+1) := weaken (succ t)

theorem skipDummy_env {n:Nat}(w v:Nat)(x:Args n):
    evalSub skipDummy (push w (push v x))=push w x := by
  funext j;cases j using Fin.cases <;>rfl

theorem boundedTest_exact {n:Nat}(t:Term n)(p:OpenFormula (n+1))(w v:Nat)(x:Args n):
    evalTerm (boundedTest t p) (push w (push v x))=1 ↔
      w≤evalTerm t x ∧ standardEval (push w x) p := by
  rw [boundedTest,eval_subst,skipDummy_env,testOpen_exact,boolNum_true]
  change (w≤evalTerm (weaken t) (push w x) ∧ _)↔_
  rw [eval_weaken]

theorem liftedBound_paid {n:Nat}(t:Term n)(p:OpenFormula (n+1))
    (x:Args (n+1))(w:Nat):
    evalTerm (boundedTest t p) (push w x)=1 → w<evalTerm (liftedBound t) x := by
  let v:=x 0
  let r:=tail x
  have hx:push v r=x:=by funext j;cases j using Fin.cases <;>rfl
  rw [←hx,boundedTest_exact,liftedBound,eval_weaken]
  change (_∧_)→w<evalTerm t r+1
  omega

/-- The physical serializer produces a canonical marked historical word;
    positivity is a trivial part of its concrete output specification. -/
def PhysicalBuilderMarked : Prop :=
  ∀ {n:Nat}(W:Term (n+1))(q:Term (n+2)),
    (∀ x w,evalTerm q (push w x)=1→w<evalTerm W x) →
      ∃ C:PhysicalCook q,∀ x,(evalTerm C.query x).bits≠[]

def zeroDummy {n:Nat}:Sub (n+2) (n+1) :=
  Fin.cases (.var 0) (Fin.cases z (fun j=>.var j.succ))

theorem zeroDummy_env {n:Nat}(w:Nat)(x:Args n):
    evalSub zeroDummy (push w x)=push w (push 0 x) := by
  funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>cases j using Fin.cases <;>rfl

theorem mark_drop_of_positive (w:Nat)(h:w.bits≠[]):mark w.bits.dropLast=w.bits := by
  have h' := congrArg (fun x:ATG.GrammarVPVSorted.Car .str=>x.val)
    (marked_raw (canonBits w) h)
  exact h'

/-- Literal adapter: the physical native CNF verifier sees exactly one
    outer marker, and the actual formed projection receives the marker
    of the raw assignment. The dummy parameter is removed by substitution. -/
def formed_of_physical {n:Nat}(t:Term n)(p:OpenFormula (n+1))
    (C:PhysicalCook (boundedTest t p))(hmark:∀ x,(evalTerm C.query x).bits≠[]):
    FormedCook t p where
  query := substTerm (plug z) C.query
  project := substTerm zeroDummy (projectTerm (certClock C.width))
  complete := by
    intro x h
    obtain ⟨y,hy,hp⟩:=h
    let a:=valuationWord C.tm C.width C.time (push 0 x) y
    refine ⟨a,?_⟩
    have hq:evalTerm (substTerm (plug z) C.query) x=evalTerm C.query (push 0 x):=by
      rw [eval_subst]
      congr 1
      funext j; cases j using Fin.cases <;> rfl
    have hc:=C.lifts (push 0 x) y ((boundedTest_exact t p y 0 x).mpr ⟨hy,hp⟩)
    change RawParser.verify (mark (evalTerm (substTerm (plug z) C.query) x).bits.dropLast) (mark a)=true
    rw [hq,mark_drop_of_positive _ (hmark (push 0 x))]
    exact hc
  sound := by
    intro x a h
    have hq:evalTerm (substTerm (plug z) C.query) x=evalTerm C.query (push 0 x):=by
      rw [eval_subst]
      congr 1
      funext j; cases j using Fin.cases <;> rfl
    change RawParser.verify (mark (evalTerm (substTerm (plug z) C.query) x).bits.dropLast) (mark a)=true at h
    rw [hq,mark_drop_of_positive _ (hmark (push 0 x)),←markNum_bits] at h
    have hc:=C.projects (push 0 x) (markNum a) h
    rw [eval_subst,zeroDummy_env,projectTerm_exact,←G2428.size_bits,certClock_exact]
    exact (boundedTest_exact t p _ 0 x).mp hc

theorem formed_builder_from_physical (build:PhysicalBuilderMarked):
    ∀ {n:Nat}(t:Term n)(p:OpenFormula (n+1)),Nonempty (FormedCook t p) := by
  intro n t p
  obtain ⟨C,hC⟩:=build (liftedBound t) (boundedTest t p) (liftedBound_paid t p)
  exact ⟨formed_of_physical t p C hC⟩

theorem U3_of_physical_builder (io:IOUS V FP H)(h:ConventionalNPCoNP)(cook:PhysicalBuilderMarked):
    ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  U3_of_formed_cook io h (formed_builder_from_physical cook)

theorem I4_of_physical_builder (io:IOUS V FP H)(h:ConventionalNPCoNP)(hne:PneqNP)
    (cook:PhysicalBuilderMarked):
    ¬ ProvableWith T2PlusExtra BinaryTDec ∧ ¬ ProvableWith T2PlusExtra (.not BinaryTDec) :=
  I4_of_formed_cook io h hne (formed_builder_from_physical cook)

#print axioms boundedTest_exact
#print axioms liftedBound_paid
#print axioms formed_of_physical
#print axioms formed_builder_from_physical
#print axioms U3_of_physical_builder
#print axioms I4_of_physical_builder
end
end ATG.PaperII.FormedStrictCook2454
