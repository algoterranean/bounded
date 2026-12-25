import PaperIIFormedMCVP
import PaperIISourceV0Comprehension1070
import TV0ActualMCVP

/-! The exact formed source model has actual represented MCVP witnesses
at every old numerical and string environment, not an assumed
polynomially bounded truth oracle. The genuine formed recurrence
supplies the coordinate history, and bounded old-language transfer
descends the literal displayed Def.8.43 matrix. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceMCVP1070
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.LiteralFormulaCoord
open ATG.PaperII.SourceOldBinding1069 ATG.PaperII.SourceFiniteEnv1070
open ATG.PaperII.SourceV0Comprehension1070
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVFormation
open ATG.GrammarVPVSchemes ATG.GrammarVPVProofSemantics ATG.GrammarVPVLanguage
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.MonotoneTV0
open ATG.GuardedResourcePrograms ATGPaperIIIV0Arith
open FormedMCVP
noncomputable section
abbrev Bits:=PaperI.Native.Bits

def repArgs {U:Large Bits}{f:Nat→Routine}(N:Nat→TRep U f .num)(S:Nat→TRep U f .str):
    REnv U f FormedMCVP.Arg:=fun j=>by
  refine Fin.cases ?_ (fun k=>?_) j
  · exact N 0
  · refine Fin.cases ?_ (fun l=>?_) k
    · exact N 1
    · refine Fin.cases ?_ (fun m=>?_) l
      · exact S 0
      · refine Fin.cases ?_ (fun n=>Fin.cases ?_ (fun t=>Fin.elim0 t) n) m
        · exact S 1
        · exact S 2

theorem repArgs_eval {U:Large Bits}{f:Nat→Routine}(N:Nat→TRep U f .num)(S:Nat→TRep U f .str)(a:Bits):
    (fun j=>(repArgs N S j).1 a)=
      FormedMCVP.args ((N 0).1 a) ((N 1).1 a) ((S 0).1 a) ((S 1).1 a) ((S 2).1 a):=by
  funext j
  fin_cases j <;> rfl

def witness (U:Large Bits)(f:Nat→Routine)(cl:CNClosed U f)
    (N:Nat→TRep U f .num)(S:Nat→TRep U f .str):TRep U f .str:=
  let r:=rpush .num (N 1) (repArgs N S)
  ⟨fun a=>(realizeCode recCode).run (fun j=>(r j).1 a),
    cl.formed recCode _ (fun j=>(r j).2)⟩
theorem witness_exact (U:Large Bits)(f:Nat→Routine)(cl:CNClosed U f)
    (N:Nat→TRep U f .num)(S:Nat→TRep U f .str)(a:Bits):
    (witness U f cl N S).1 a=
      run ((N 0).1 a) ((N 1).1 a) ((S 0).1 a) ((S 1).1 a) ((S 2).1 a) ((N 1).1 a):=by
  unfold witness run
  simp only [Subtype.coe_mk]
  rw [SourceBoundedCoord1069.rpush_env,repArgs_eval]

theorem pointwise_mcvp (n:NEnv stdCanonical)(s:SEnv stdCanonical):
    Eval stdCanonical n (ATG.TwoSorted.push
      (run (n 0) (n 1) (s 0) (s 1) (s 2) (n 1)) s) mcvpMatrix:=by
  apply (mcvpView_exact _ _ _).mpr
  let g:Nat:=n 0
  let d:Nat:=n 1
  let E:Str:=s 0
  let G:Str:=s 1
  let I:Str:=s 2
  let Y:=run g d E G I d
  change MCVPView stdCanonical g d E G I Y
  unfold MCVPView
  intro x hx z hz
  change Nat at x z
  change x≤g∧x≠g at hx
  change z≤d∧z≠d at hz
  have hX:x < g:=Nat.lt_iff_le_and_ne.mpr hx
  have hZ:z < d:=Nat.lt_iff_le_and_ne.mpr hz
  have hBase:=table_value g d E.val G.val I.val 0 x (Nat.zero_le _) hX
  have hNext:=table_value g d E.val G.val I.val (z+1) x (by omega) hX
  have hOld (u:Nat)(hu:u < g):=table_value g d E.val G.val I.val z u (Nat.le_of_lt hZ) hu
  have pairStd (a b:Nat):pairM stdCanonical a b=pairN a b:=by
    change (a+b)*(a+b+1)+(b+b)=pairN a b
    unfold pairN
    omega
  unfold stdCanonical at pairStd
  simp only [ATGPaperIIIV0Arith.strict,ATGPaperIIIV0Arith.suc,stdCanonical]
  simp only [pairStd]
  change (rawBit (pairN 0 x) Y.val↔rawBit x I.val)∧
    (rawBit (pairN (z+1) x) Y.val↔
     (rawBit (pairN (z+1) x) G.val∧∀ u:Nat, (u ≤ g∧u≠g) →
        rawBit (pairN (pairN z u) x) E.val → rawBit (pairN z u) Y.val)∨
     (¬rawBit (pairN (z+1) x) G.val∧∃ u:Nat,(u ≤ g∧u≠g)∧
        rawBit (pairN (pairN z u) x) E.val∧rawBit (pairN z u) Y.val))
  rw [show Y.val=trim (table g d E.val G.val I.val) from run_table _ _ _ _ _,hBase,hNext]
  refine ⟨Iff.rfl,?_⟩
  change ((rawBit (pairN (z+1) x) G.val∧∀ u < g,rawBit (pairN (pairN z u) x) E.val →
      gateValue g E.val G.val I.val z u)∨
    (¬rawBit (pairN (z+1) x) G.val∧∃ u < g,rawBit (pairN (pairN z u) x) E.val∧
      gateValue g E.val G.val I.val z u))↔_
  constructor
  · rintro (⟨hG,ha⟩|⟨hG,u,hu,he,hV⟩)
    · exact Or.inl ⟨hG,fun u hu he=>(hOld u (Nat.lt_iff_le_and_ne.mpr hu)).mpr
        (ha u (Nat.lt_iff_le_and_ne.mpr hu) he)⟩
    · exact Or.inr ⟨hG,u,Nat.lt_iff_le_and_ne.mp hu,he,(hOld u hu).mpr hV⟩
  · rintro (⟨hG,ha⟩|⟨hG,u,hu,he,hV⟩)
    · exact Or.inl ⟨hG,fun u hu he=>(hOld u hu).mp (ha u (Nat.lt_iff_le_and_ne.mp hu) he)⟩
    · have hu':u < g:=Nat.lt_iff_le_and_ne.mpr hu
      exact Or.inr ⟨hG,u,hu',he,(hOld u hu').mp hV⟩

theorem old_mcvp (U:Large Bits)(f:Nat→Routine)(cl:CNClosed U f)
    (n:NEnv (oldModel U f cl))(s:SEnv (oldModel U f cl)):
    Holds (oldModel U f cl) n s MCVP:=by
  let N:Nat→TRep U f .num:=fun i=>chooseRep (n i)
  let S:Nat→TRep U f .str:=fun i=>chooseRep (s i)
  let Y:=witness U f cl N S
  let y:(oldModel U f cl).Str:=qrep Y.1 Y.2
  have hn:qN N=n:=funext (fun i=>chooseRep_eq (n i))
  have hs:qS S=s:=funext (fun i=>chooseRep_eq (s i))
  have hY:qS (ATG.TwoSorted.push Y S)=ATG.TwoSorted.push y s:=by
    rw [←hs]
    funext i
    cases i <;> rfl
  change ∃ Z:(oldModel U f cl).Str,Eval (oldModel U f cl) n (ATG.TwoSorted.push Z s) mcvpMatrix
  refine ⟨y,?_⟩
  rw [←hn,←hY]
  apply (all_old_bounded U f cl _ N (ATG.TwoSorted.push Y S)).mpr
  apply U.mono _ U.whole
  intro a _
  have hpush:(fun j=>(ATG.TwoSorted.push Y S j).1 a)=ATG.TwoSorted.push (Y.1 a) (fun j=>(S j).1 a):=by
    funext j;cases j <;> rfl
  rw [hpush]
  change Eval stdCanonical (fun i=>(N i).1 a) (ATG.TwoSorted.push ((witness U f cl N S).1 a) (fun i=>(S i).1 a)) mcvpMatrix
  rw [witness_exact]
  exact pointwise_mcvp (fun i=>(N i).1 a) (fun i=>(S i).1 a)

theorem old_satisfies_TV0 (U:Large Bits)(f:Nat→Routine)(cl:CNClosed U f):
    Satisfies (oldModel U f cl) TV0Axiom:=by
  intro p hp n s
  rcases hp with hp|rfl
  · exact old_satisfies_V0 U f cl p hp n s
  · exact old_mcvp U f cl n s

#print axioms repArgs_eval
#print axioms witness_exact
#print axioms pointwise_mcvp
#print axioms old_mcvp
#print axioms old_satisfies_TV0
end
end ATG.PaperII.SourceMCVP1070
