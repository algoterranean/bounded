import GuardedModuloCompilerCoordinates
import PaperIPrefixGeneric

/-! The same exact literal acquisition formulas define the coordinate
standard compiler and represented advice-hull source. -/
namespace ATG.GuardedModuloCompiler
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdviceSeedModel ATG.GuardedAdviceModClosure ATG.GuardedAdviceAppointment
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixAcquire PaperI.PrefixRecord
open PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixAssignment
open PaperI.PrefixBudget PaperI.PrefixStandard PaperI.PrefixVerifier PaperI.PrefixGeneric
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModSyntax ATGPaperIIIModTheory
open ATG.StandardV0
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def mTable (M : Model) (H : Satisfies M V0.Axiom) (q : Nat) (t : M.Num) (X : M.Str) : M.Str :=
  (table_acquire_v0_exists M H (formulaDepth (modFormula q)) (modFormula q)
    (modelArgs M q t (fun _=>X)) (fun _=>X)).choose

theorem mTable_acq (M : Model) (H : Satisfies M V0.Axiom) (q : Nat) (t : M.Num) (X : M.Str) :
    Eval M (modelArgs M q t (fun _=>X)) (push (mTable M H q t X) (fun _=>X)) (acqSpec (tableBody q) (tableBound q)) :=
  (acqSpec_sem M _ _ _ _ _).mpr (table_acquire_v0_exists M H _ _ _ _).choose_spec

def mRaw (M : Model) (H : Satisfies M V0.Axiom) (q : Nat) (t : M.Num) (X : M.Str) : M.Str :=
  (emit_v0_exists M H (emitArgs M q t (fun _=>X)) (fun _=>mTable M H q t X)).choose

theorem mRaw_acq (M : Model) (H : Satisfies M V0.Axiom) (q : Nat) (t : M.Num) (X : M.Str) :
    Eval M (emitArgs M q t (fun _=>X)) (push (mRaw M H q t X) (fun _=>mTable M H q t X)) (acqSpec emitFormula emitBound) :=
  (acqSpec_sem M _ _ _ _ _).mpr (emit_v0_exists M H _ _).choose_spec

def stdX (X : List Bool) : stdCanonical.Str := ⟨trim X,trim_canon X⟩

def standardTable (q t : Nat) (X : List Bool) : List Bool :=
  (mTable stdCanonical std_satisfies_V0 q t (stdX X)).val
def standardRaw (q t : Nat) (X : List Bool) : List Bool :=
  (mRaw stdCanonical std_satisfies_V0 q t (stdX X)).val

theorem standardTable_canon (q t : Nat) (X : List Bool) : Canon (standardTable q t X) :=
  (mTable stdCanonical std_satisfies_V0 q t (stdX X)).property

theorem standardRaw_canon (q t : Nat) (X : List Bool) : Canon (standardRaw q t X) :=
  (mRaw stdCanonical std_satisfies_V0 q t (stdX X)).property

theorem modelArgs_std (q t : Nat) (X : stdCanonical.Str) :
    modelArgs stdCanonical q t (fun _=>X)=modelArgs stdModel q t (fun _=>X.val) := by
  funext j; exact std_termI _ _ _

theorem emitArgs_std (q t : Nat) (X : stdCanonical.Str) :
    emitArgs stdCanonical q t (fun _=>X)=emitArgs stdModel q t (fun _=>X.val) := by
  funext j; exact std_termI _ _ _

theorem standardTable_acq (q t : Nat) (X : List Bool) :
    Eval stdModel (modelArgs stdModel q t (fun _=>trim X))
      (push (standardTable q t X) (fun _=>trim X)) (acqSpec (tableBody q) (tableBound q)) := by
  have h:=(std_evalI _ _ _).mp (mTable_acq stdCanonical std_satisfies_V0 q t (stdX X))
  rw [modelArgs_std] at h
  have he : (fun i=> (push (mTable stdCanonical std_satisfies_V0 q t (stdX X)) (fun _=>stdX X) i).val)=
      push (standardTable q t X) (fun _=>trim X) := by
    funext i; cases i <;> rfl
  rw [he] at h
  exact h

theorem standardRaw_acq (q t : Nat) (X : List Bool) :
    Eval stdModel (emitArgs stdModel q t (fun _=>trim X))
      (push (standardRaw q t X) (fun _=>standardTable q t X)) (acqSpec emitFormula emitBound) := by
  have h:=(std_evalI _ _ _).mp (mRaw_acq stdCanonical std_satisfies_V0 q t (stdX X))
  rw [emitArgs_std] at h
  exact h

theorem actualTable_coordinates (G : AdviceSeed) (q : Nat) (t : (hull G).Num) :
    let Z:=mTable (hull G) (actual_satisfies_V0 G) q t (inputStr G)
    ∀ᶠ i in (U : Filter Nat),sr G (sName G Z) i=standardTable q (nr G (nName G t) i) (G.input i) := by
  dsimp only
  let Z:=mTable (hull G) (actual_satisfies_V0 G) q t (inputStr G)
  let s : SEnv (hull G):=fun _=>inputStr G
  let S : SR:=fun _ i=>trim (G.input i)
  let n := modelArgs (hull G) q t s
  let N : NR:=fun j i=>modelArgs stdModel q (nr G (nName G t) i) (strAt S i) j
  have hs : Srep S=(emb G).sImage s := by funext j; exact (named_input G).symm
  have hn := (arg_coordinates G q t s S hs).1
  have he := acq_coordinates G (tableBody q) (tableBound q) n s Z N S hn hs
    (mTable_acq (hull G) (actual_satisfies_V0 G) q t (inputStr G))
  apply he.mono
  intro i hi
  exact acquisition_unique _ _ _ _ _ _ (sr_canon G (sName G Z) i)
    (standardTable_canon _ _ _) hi (standardTable_acq _ _ _)

theorem actualRaw_coordinates (G : AdviceSeed) (q : Nat) (t : (hull G).Num) :
    (emb G).str (mRaw (hull G) (actual_satisfies_V0 G) q t (inputStr G))=
    ofStrings (fun i=>standardRaw q (nr G (nName G t) i) (G.input i)) := by
  let Z:=mTable (hull G) (actual_satisfies_V0 G) q t (inputStr G)
  let V:=mRaw (hull G) (actual_satisfies_V0 G) q t (inputStr G)
  let s : SEnv (hull G):=fun _=>inputStr G
  let S : SR:=fun _ i=>trim (G.input i)
  let n := emitArgs (hull G) q t s
  let N : NR:=fun j i=>emitArgs stdModel q (nr G (nName G t) i) (strAt S i) j
  let z : SEnv (hull G):=fun _=>Z
  let ZR : SR:=fun _ i=>sr G (sName G Z) i
  have hs : Srep S=(emb G).sImage s := by funext j; exact (named_input G).symm
  have hz : Srep ZR=(emb G).sImage z := by funext j; exact sName_den G Z
  have hn := (arg_coordinates G q t s S hs).2
  have he:=acq_coordinates G emitFormula emitBound n z V N ZR hn hz
    (mRaw_acq (hull G) (actual_satisfies_V0 G) q t (inputStr G))
  change V.val=_
  rw [←sName_den G V]
  apply (str_seq_eq _ _).mpr
  apply (he.and (actualTable_coordinates G q t)).mono
  intro i hi
  have hi' := hi.1
  have hz' : strAt ZR i=(fun _=>standardTable q (nr G (nName G t) i) (G.input i)) := by
    funext j; exact hi.2
  rw [hz'] at hi'
  exact acquisition_unique _ _ _ _ _ _ (sr_canon G (sName G V) i)
    (standardRaw_canon _ _ _) hi' (standardRaw_acq _ _ _)

#print axioms mTable_acq
#print axioms mRaw_acq
#print axioms standardTable_canon
#print axioms standardRaw_canon
#print axioms modelArgs_std
#print axioms emitArgs_std
#print axioms standardTable_acq
#print axioms standardRaw_acq
#print axioms actualTable_coordinates
#print axioms actualRaw_coordinates

end
end ATG.GuardedModuloCompiler
