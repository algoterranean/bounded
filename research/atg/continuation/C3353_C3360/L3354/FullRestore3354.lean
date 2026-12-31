import BackPhase3354
import FiniteFormula2981
namespace ATG.PAResearch.L3354
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253 ATG.PAResearch.L3346
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 4
local notation "B" => num M 17
local notation "O" => num M 19

-- Only fixed exterior scan cases are required for the rewind table.
def FiniteBack3354(q b e W exit:A.α):Prop:=
  ∀a w0 w1 w2 w3 w4:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→
    let r:=scanRowI M B (num M a) (num M w0) (num M w1) (num M w2) (num M w3) (num M w4)
    pairAtI M e (actionAtI M q b r J) (num M w4)∧
    (w4≠2→destRel3229 A P q b e W r B∧
      pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) A.zero)∧
    (w4=2→destRel3229 A P q b e W r exit∧
      pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) (num M 2))

include P in
theorem finiteBack3354(q b e W exit:A.α)(h:FiniteBack3354 A P q b e W exit):
    BackTable3354 A P q b e W exit:=by
  intro a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4
  obtain ⟨a',ha',ea⟩:=finiteIndex2973 A P a 3 ha
  obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 h0
  obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 h1
  obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 h2
  obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 h3
  obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 h4
  subst a;subst w0;subst w1;subst w2;subst w3;subst w4
  obtain ⟨hWr,hA,hB⟩:=h a' v0 v1 v2 v3 v4 ha' hv0 hv1 hv2 hv3 hv4
  exact ⟨hWr,fun hn=>hA (fun he=>hn (congrArg (num M) he)),fun he=>hB (numInj2981 A P he)⟩

-- Compose the two literal inductions into the entire actual O restore
-- and return macro in the SAME genuine packed native history.
include P in
theorem fullRestore3354(s q b n T start e W F:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hForward:RestoreTable3346 A P q b e W)
    (hBack:BackTable3354 A P q b e W O)
    (hq:ltP A B q)
    (hEnd:leP A (A.succ (A.add (A.succ (A.add start s)) s)) T)
    (hSize:leP A (A.succ s) T)
    (hBase:RestoreCore3346 A P A.zero s q b n T start W):
    let row:=A.succ (A.add (A.succ (A.add start s)) s)
    (M).bit (stateAtI M q b n T row O) W∧
    (M).bit (headAtI M q b n T row J (M).one) W∧
    Restored3354 A P q b n T row s W:=by
  let r:=A.succ (A.add start s)
  have hr:leP A r T:=le_trans A C _ _ _ (add_ge_left A r s)
    (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C (A.add r s))) hEnd)
  have hR:ltP A (A.add start s) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) hr
  have hq':ltP A (num M 15) q:=le_lt_trans A C _ _ _ (numMono2965 A P 15 17 (by decide)) hq
  obtain ⟨hState,hHead,hSlots,hLeft,hRight⟩:=restoreExit3346 A P s q b n T start e W F hTrace hForward hq' hR hSize hBase
  have hInit:BackCore3354 A P A.zero s q b n T r W:=by
    refine ⟨s,zero_add A C _,?_⟩
    rw [(C).add0]
    exact ⟨hState,hHead,hSlots,hLeft,hRight⟩
  have hL:ltP A (A.add r s) T:=(succ_le_lt A C _ _).mp hEnd
  exact backExit3354 A P s q b n T r e W F O hTrace hBack hq hL hSize hInit

-- Exact elapsed expression is start+2(s+1); no variable hidden cap.
include P in
theorem restoreTime3354(start s:A.α):
    A.succ (A.add (A.succ (A.add start s)) s)=A.add start (A.mul (twoA A) (A.succ s)):=by
  calc
    _ = A.succ (A.succ (A.add start (A.add s s))) := by rw [succ_add A C,add_assoc A C]
    _ = A.add start (A.add (A.succ s) (A.succ s)) := by rw [(C).addS,succ_add A C,(C).addS,(C).addS]
    _ = _ := by rw [two_mul A C]

#print axioms finiteBack3354
#print axioms fullRestore3354
#print axioms restoreTime3354
end ATG.PAResearch.L3354
