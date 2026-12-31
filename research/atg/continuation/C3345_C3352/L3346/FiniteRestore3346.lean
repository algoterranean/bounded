import RestorePhase3346
import FiniteFormula2981
namespace ATG.PAResearch.L3346
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 4
local notation "S" => num M 15
local notation "Z" => num M 17

-- The table hypothesis really is only 972 fixed scan rows. There is
-- no demand about nonstandard scan values or arbitrary trace outcomes.
-- The standard cases still assert actual represented code/rank bits.
def FiniteRestore3346(q b e W:A.α):Prop:=
  ∀a w0 w1 w2 w3 w4:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→
    let r:=scanRowI M S (num M a) (num M w0) (num M w1) (num M w2) (num M w3) (num M w4)
    (w4≠2→destRel3229 A P q b e W r S∧pairAtI M e (actionAtI M q b r J) (M).one∧
      pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) (num M 2))∧
    (w4=2→destRel3229 A P q b e W r Z∧pairAtI M e (actionAtI M q b r J) (num M 2)∧
      pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) J)) A.zero)

include P in
theorem finiteRestore3346(q b e W:A.α)(h:FiniteRestore3346 A P q b e W):
    RestoreTable3346 A P q b e W:=by
  intro a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4
  obtain ⟨a',ha',ea⟩:=finiteIndex2973 A P a 3 ha
  obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 h0
  obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 h1
  obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 h2
  obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 h3
  obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 h4
  subst a;subst w0;subst w1;subst w2;subst w3;subst w4
  obtain ⟨hA,hB⟩:=h a' v0 v1 v2 v3 v4 ha' hv0 hv1 hv2 hv3 hv4
  exact ⟨fun hn=>hA (fun he=>hn (congrArg (num M) he)),fun he=>hB (numInj2981 A P he)⟩
#print axioms finiteRestore3346
end ATG.PAResearch.L3346
