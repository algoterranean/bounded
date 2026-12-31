import FixedCodeProof3293
import LiteralCollection2845
import NativeWindowPA2925
namespace ATG.PAResearch.L3313
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3285 ATG.PAResearch.L3293
open Arithmetic (feval push)
set_option maxHeartbeats 4000000
attribute [local irreducible] pinnedRun3285
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
def familyEnv3313(F N:A.α):A.Env:=push F (push N (fun _=>A.zero))
def familyMap3313:TS
  | 0=>.var 0
  | 1=>.var 2
  | _=>.zero
def runMap3313:TS
  | 0=>.var 4
  | 1=>.var 1
  | _=>.var 0
-- Matrix [d,N,dummy,e]; bind actual F and check literal graph+run.
def familyDegree3313(G:DFormula):DFormula:=
  .ex (dand (substF familyMap3313 G)
    (dor (substF runMap3313 (pinnedRun3285 true))
         (substF runMap3313 (pinnedRun3285 false))))
include P in
theorem familyDegreeExact3313(G:DFormula)(e d N h:A.α):
    feval A (matrixEnv2829 A e h N d) (familyDegree3313 G)↔
    ∃F,feval A (familyEnv3313 A F N) G ∧
      (NumericTerminal A P true e F d∨NumericTerminal A P false e F d):=by
  unfold familyDegree3313
  change (∃F,feval A (push F (matrixEnv2829 A e h N d)) (dand _ _))↔_
  have hg(F:A.α):Arithmetic.envT A (push F (matrixEnv2829 A e h N d)) familyMap3313=familyEnv3313 A F N:=by
    funext i;rcases i with _|_|i<;>rfl
  have hr(F:A.α):Arithmetic.envT A (push F (matrixEnv2829 A e h N d)) runMap3313=correctEnv3285 A e d F:=by
    funext i;rcases i with _|_|i<;>rfl
  simp only [Arithmetic.dand_eval,Arithmetic.dor_eval,Arithmetic.substF_eval,hg,hr,pinnedRunExact3285 A P]

include P in
theorem familyPrefixClock3313(G:DFormula)(e K:A.α)
    (hgen:∀N,∃F,feval A (familyEnv3313 A F N) G∧F≠A.zero)
    (huniq:∀N F F',feval A (familyEnv3313 A F N) G→feval A (familyEnv3313 A F' N) G→F=F')
    (htotal:Total3293 A P e):
    ∃D,∀N F,ltP A N K→feval A (familyEnv3313 A F N) G→
      NumericTerminal A P true e F D∨NumericTerminal A P false e F D:=by
  have h:∀N,∃d,feval A (matrixEnv2829 A e A.zero N d) (familyDegree3313 G):=by
    intro N
    obtain ⟨F,hF,hn⟩:=hgen N
    obtain ⟨d,hd⟩:=htotal F hn
    exact ⟨d,(familyDegreeExact3313 A P G e d N A.zero).mpr ⟨F,hF,hd⟩⟩
  obtain ⟨B,hB⟩:=collectionTotal2845 A P (familyDegree3313 G) e A.zero h K
  refine ⟨B,?_⟩
  intro N F hN hF
  obtain ⟨d,hd,hr⟩:=hB N hN
  obtain ⟨F',hF',ht⟩:=(familyDegreeExact3313 A P G e d N A.zero).mp hr
  have he:=huniq N F F' hF hF'
  subst F'
  rcases ht with ht|ht
  · exact Or.inl (nativeTerminalMono2925 A P true e F d B (lt_le A _ _ hd) ht)
  · exact Or.inr (nativeTerminalMono2925 A P false e F d B (lt_le A _ _ hd) ht)

include P in
theorem familyEventuallyClock3313(G:DFormula)(e K d0:A.α)
    (hgen:∀N,∃F,feval A (familyEnv3313 A F N) G∧F≠A.zero)
    (huniq:∀N F F',feval A (familyEnv3313 A F N) G→feval A (familyEnv3313 A F' N) G→F=F')
    (htotal:Total3293 A P e)
    (hfast:∀N F,leP A K N→feval A (familyEnv3313 A F N) G→
      NumericTerminal A P true e F d0∨NumericTerminal A P false e F d0):
    ∃D,leP A (oneA A) D∧∀N F,feval A (familyEnv3313 A F N) G→
      NumericTerminal A P true e F D∨NumericTerminal A P false e F D:=by
  obtain ⟨B,hB⟩:=familyPrefixClock3313 A P G e K hgen huniq htotal
  let D:=A.succ (A.add B d0)
  have hBD:leP A B D:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hdD:leP A d0 D:=le_trans A C _ _ _ (add_ge_right A C _ _) (lt_le A _ _ (lt_self_succ A C _))
  refine ⟨D,(succ_le_lt A C _ _).mpr (succ_pos A C _),?_⟩
  intro N F hF
  rcases le_total A C K N with hKN|hNK
  · rcases hfast N F hKN hF with ht|ht
    · exact Or.inl (nativeTerminalMono2925 A P true e F d0 D hdD ht)
    · exact Or.inr (nativeTerminalMono2925 A P false e F d0 D hdD ht)
  · by_cases he:N=K
    · subst N
      rcases hfast K F (le_refl A C _) hF with ht|ht
      · exact Or.inl (nativeTerminalMono2925 A P true e F d0 D hdD ht)
      · exact Or.inr (nativeTerminalMono2925 A P false e F d0 D hdD ht)
    · have hl:ltP A N K:=(strictPA3085 A P _ _).mp ⟨hNK,he⟩
      rcases hB N F hl hF with ht|ht
      · exact Or.inl (nativeTerminalMono2925 A P true e F B D hBD ht)
      · exact Or.inr (nativeTerminalMono2925 A P false e F B D hBD ht)
#print axioms familyDegreeExact3313
#print axioms familyPrefixClock3313
#print axioms familyEventuallyClock3313
end ATG.PAResearch.L3313
