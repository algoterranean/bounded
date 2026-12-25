import GuardedModuloCompilerCorrect
import PaperIOrdinaryVerifier

/-! Actual generic native-prefix common compiler, with variable machine
header and input rather than the fixed modulo scanner. The represented
chosen physical table and exact unary raw CNF share their standard
coordinate word by bounded acquisition uniqueness. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedModuloCompiler ATG.StandardV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.PrefixCNF PaperI.PrefixAcquire PaperI.PrefixRecord PaperI.PrefixInternal
open PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixAssignment PaperI.PrefixBudget
open PaperI.PrefixStandard PaperI.PrefixVerifier PaperI.PrefixGeneric
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def hardCompilerTable (M : Model) (H : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) : M.Str :=
  (native_table_v0_exists M H .search n s).choose

def hardCompilerEmitEnv (M : Model) (n : NEnv M) : NEnv M :=
  fun i=>if i=0 then rowsI M (n 5) (formulaDepth (validNativeTraceFormula .search))
    else if i=1 then n 6 else n 7

def hardCompilerRaw (M : Model) (H : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) : M.Str :=
  (emit_v0_exists M H (hardCompilerEmitEnv M n) (fun _=>hardCompilerTable M H n s)).choose

theorem hardCompilerTable_acq (M : Model) (H : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    Eval M n (push (hardCompilerTable M H n s) s)
      (acqSpec (nativeTableFormula .search) (nativeTableBound .search)) :=
  (acqSpec_sem M _ _ _ _ _).mpr (native_table_v0_exists M H .search n s).choose_spec

theorem hardCompilerRaw_acq (M : Model) (H : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    Eval M (hardCompilerEmitEnv M n) (push (hardCompilerRaw M H n s) (fun _=>hardCompilerTable M H n s))
      (acqSpec emitFormula emitBound) :=
  (acqSpec_sem M _ _ _ _ _).mpr (emit_v0_exists M H _ _).choose_spec

theorem hardCompilerTable_data (M : Model) (H : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    let p:=validNativeTraceFormula .search
    let d:=formulaDepth p
    PopulatedTableI M (n 4) (n 5) (n 7) (n 6) d
      (expandM M (fun i=>n (min i 3)) (n 4) s p) (hardCompilerTable M H n s) := by
  have h:=generic_chosen_table_data M H (validNativeTraceFormula .search) (native_NoSE .search) (formulaDepth (validNativeTraceFormula .search)) n s
  dsimp only
  have he:(fun i=>n (min i 3))=(fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) := by
    funext i;by_cases hi:i<3
    · interval_cases i <;> rfl
    · rw [Nat.min_eq_right (by omega : (3 : Nat) ≤ i)]
      simp [show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
  rw [he]
  exact h

theorem hardCompilerRaw_data (M : Model) (H : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    let d:=formulaDepth (validNativeTraceFormula .search)
    let rows:=rowsI M (n 5) d
    let Z:=hardCompilerTable M H n s
    let V:=hardCompilerRaw M H n s
    M.length V=suc M (MMarkerAddr M rows (n 6)) ∧
    (∀ j,strict M j (M.length V)→(M.bit j V↔MEmitBit M (n 7) rows (n 6) j Z)) := by
  dsimp only
  let e:=hardCompilerEmitEnv M n
  let Z:=hardCompilerTable M H n s
  let V:=hardCompilerRaw M H n s
  obtain ⟨hV,hbits⟩:=(emit_v0_exists M H e (fun _=>Z)).choose_spec
  change M.length V=evalTerm M e (fun _=>Z) emitBound at hV
  have he : evalTerm M e (fun _=>Z) emitBound=suc M (MMarkerAddr M (e 0) (e 1)) := by
    simp [emitBound,markerAddr,tokenCount,succ,times,N,plus,free,mul,add,one,numeral,evalTerm,suc,mval_C,MMarkerAddr,MTokenCount]
    rfl
  refine ⟨hV.trans he,?_⟩
  intro j hj
  have h : strict M j (evalTerm M e (fun _=>Z) emitBound) := hV ▸ hj
  exact (hbits j h).trans (emit_native_semI M (push j e) (fun _=>Z))

/-- The chosen compiler (not an existentially unspecified raw word) is
legal and expresses genuine represented native history existence. -/
theorem hardCompiler_correct (M : Model) (H : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M)
    (hw : let p:=validNativeTraceFormula .search
      MWell (n 4) (n 5) (formulaDepth p) (expandM M (fun i=>n (min i 3)) (n 4) s p))
    (hL : n 6=commonLen M (commonU M (n 4) (n 5) (formulaDepth (validNativeTraceFormula .search))))
    (hD : n 7=commonD M (commonU M (n 4) (n 5) (formulaDepth (validNativeTraceFormula .search)))) :
    let V:=hardCompilerRaw M H n s
    RawValidI M V ∧
      (OrdinarySatI M V ↔ ∃ W : M.Str,M.length W=n 4∧
         Eval M (fun i=>n (min i 3)) (replaceTrace M s W) (validNativeTraceFormula .search)) := by
  dsimp only at hw ⊢
  let p:=validNativeTraceFormula .search
  let d:=formulaDepth p
  let ν:=fun i=>n (min i 3)
  let F:=basic_facts M H s
  obtain ⟨hV,hbits⟩:=hardCompilerRaw_data M H n s
  have hz:=hardCompilerTable_data M H n s
  rw [hD,hL] at hz hbits
  rw [hL] at hV
  have hb : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M (n 5) d)
      (commonLen M (commonU M (n 4) (n 5) d))))→
      (M.bit j (hardCompilerRaw M H n s)↔MEmitBit M (commonD M (commonU M (n 4) (n 5) d))
        (rowsI M (n 5) d) (commonLen M (commonU M (n 4) (n 5) d)) j (hardCompilerTable M H n s)) :=
    fun j hj=>hbits j (hV.symm ▸ hj)
  have hv:=emitted_raw_validI H s _ _ _ _ _ _ hw hz hV hb
  have hne : M.length (hardCompilerRaw M H n s)≠M.one := by
    intro he
    have hn:=hV.symm.trans he
    have hz0 : suc M M.zero=M.one := by unfold suc; exact zero_add F H s _
    rw [←hz0] at hn
    exact marker_addr_nonzero M H s _ _ (F.B2 _ _ hn)
  refine ⟨hv,(ordinary_sat_nonempty M _ hne ν).trans ?_⟩
  exact fixed_native_raw_bridgeI F H s .search ν (n 4) (n 5) _ _ hw hz hV hb

#print axioms hardCompilerTable_acq
#print axioms hardCompilerRaw_acq
#print axioms hardCompilerTable_data
#print axioms hardCompilerRaw_data
#print axioms hardCompiler_correct
end
end PaperI.HardNative
