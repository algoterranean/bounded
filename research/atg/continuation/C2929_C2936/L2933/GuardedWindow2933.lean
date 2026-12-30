import PhysicalWindow2933
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open Arithmetic (feval push)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def legal2933(z:A.α):Prop:=
    Eval M (fun _=>A.zero) (fun _=>z) rawValidCNFFormula ∧
    Check A P markCheckD (fun _=>z)

-- Exact arithmetic encoding of original raw grammar and marker, with
-- free degree-good env [d,z,dummy,e]. Do not silently require totality
-- of exhaustive machine on improperly shaped marked words.
def legalMap2933:TS
  | 0=>.succ .zero
  | 1=>.var 1
  | _=>.var 1
def legalD2933:DFormula:=
  dand (substF legalMap2933 (checkerGraph rawValidCNFFormula (fun _=>.zero) (fun _=>.var 0)))
       (substF legalMap2933 markCheckD)

include P in
theorem legalExact2933(e z d dummy:A.α):
    feval A (matrixEnv2829 A e dummy z d) legalD2933↔legal2933 A P z:=by
  rw [←feval_expanded A C]
  unfold legalD2933 legal2933
  rw [Arithmetic.dand_eval]
  have he:Arithmetic.envT E (matrixEnv2829 A e dummy z d) legalMap2933=
      Arithmetic.push (oneA A) (fun _=>z):=by
    funext i;rcases i with _|_|i <;> rfl
  simp only [Arithmetic.substF_eval,he]
  change (Check A P (checkerGraph rawValidCNFFormula (fun _=>.zero) (fun _=>.var 0)) (fun _=>z) ∧
         Check A P markCheckD (fun _=>z))↔_
  apply and_congr _ Iff.rfl
  unfold Check
  rw [checker_graph_eval A P]
  change BoolRel A (oneA A) (Eval M (fun _=>A.zero) (fun _=>z) rawValidCNFFormula)↔_
  exact ⟨fun h=>(boolRel_one A P _ _ h).mp rfl,fun h=>Or.inl ⟨h,rfl⟩⟩

def guardedDegree2933:DFormula:=.imp legalD2933 degreeGoodD2925

include P in
theorem guardedFiniteWindow2933(e:A.α)
    (h:∀z,legal2933 A P z→
      (UnclockedTerminal2933 A P true e z∧NumericSat A P z)∨
      (UnclockedTerminal2933 A P false e z∧¬NumericSat A P z)):
    ∀N,∃D,leP A (oneA A) D∧∀z,leP A ((M).length z) N→
      legal2933 A P z→∀w,SignedPhysical2933 A P e z D w:=by
  have htot:∀z,∃d,feval A (matrixEnv2829 A e A.zero z d) guardedDegree2933:=by
    intro z
    by_cases hl:legal2933 A P z
    · have hg:= (correctUnclockedIff2933 A P e z).mpr (fun _=>h z hl)
      obtain ⟨d,hd⟩:=hg
      refine ⟨d,?_⟩
      change feval A _ legalD2933→feval A _ degreeGoodD2925
      exact fun _=>(degreeGoodModel2925 A P _ _ _ _).mpr hd
    · refine ⟨oneA A,?_⟩
      change feval A _ legalD2933→feval A _ degreeGoodD2925
      exact fun hf=>False.elim (hl ((legalExact2933 A P _ _ _ _).mp hf))
  intro N
  obtain ⟨Y,hY,_⟩:=pow_graph_total_unique A P (twoA A) N
  obtain ⟨B,hB⟩:=collectionTotal2845 A P guardedDegree2933 e A.zero htot Y
  let D:=A.succ B
  refine ⟨D,(succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr (zero_le A C B)),?_⟩
  intro z hz hl w
  have hzY:ltP A z Y:=length_numeric_bound A P z N Y hY hz
  obtain ⟨d,hd,hgd⟩:=hB z hzY
  change feval A _ legalD2933→feval A _ degreeGoodD2925 at hgd
  have hg:¬NumericBad A P e d z:=
    ((degreeGoodModel2925 A P _ _ _ _).mp
      (hgd ((legalExact2933 A P _ _ _ _).mpr hl))).2
  have hle:leP A d D:=le_trans A C _ _ _ (lt_le A _ _ hd) (lt_le A _ _ (lt_self_succ A C B))
  have hgD:=nativeGoodMono2925 A P e z d D hle hg
  have hg':(NumericTerminal A P true e z D∧NumericSat A P z)∨
      (NumericTerminal A P false e z D∧¬NumericSat A P z):=
      Classical.byContradiction (fun hn=>hgD ⟨hl.2,hn⟩)
  rcases hg' with ⟨ht,hs⟩|⟨ht,hs⟩
  · exact Or.inl ⟨(numeric_terminal_exact A P _ _ _ _).mp ht,hs⟩
  · exact Or.inr ⟨(numeric_terminal_exact A P _ _ _ _).mp ht,fun hw=>hs ⟨w,hw⟩⟩

#print axioms legalExact2933
#print axioms guardedFiniteWindow2933
end ATG.PAResearch.L2781
