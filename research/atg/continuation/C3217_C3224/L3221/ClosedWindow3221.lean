import WindowSentence3221
import BinaryCode3221
namespace ATG.PAResearch.L3213
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781
open ATG.PAResearch.L3205
open ATG.PAResearch.L2709
open PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 10000000
attribute [local irreducible] nativeWord fixedWindowD3213
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C

-- Reserved code e0 is supplied in every stage roster by definition.
-- The exact typed tuple and unrestricted stage length are unchanged.
def reservedWindow3213:DFormula:=
  substF (fun _=>embedTerm3213 nativeWord) fixedWindowD3213
theorem reservedWindowClosed3213:FBound2805 0 reservedWindow3213:=by
  unfold reservedWindow3213
  apply substF_allbound2805
  intro i
  exact embedTermBound3213 0 nativeWord

include P in
theorem reservedWindowTrue3213(ρ:A.Env):feval A ρ reservedWindow3213:=by
  rw [←feval_expanded A C]
  unfold reservedWindow3213
  rw [Arithmetic.substF_eval]
  have h:Arithmetic.envT E ρ (fun _=>embedTerm3213 nativeWord)=fun _=>embedWord2973 A nativeWord:=by
    funext i;exact embedTermExact3213 A P nativeWord ρ
  rw [h]
  exact fixedWindowTrue3213 A P

-- If the standard first-order completeness theorem is imported for the
-- literal Hilbert calculus, the exact all-model result yields syntactic PA
-- provability; this interface is explicitly external, not a proof axiom.
theorem reservedWindowProvable3213(hc:HilbertComplete2805):Nonempty (HilbertPA reservedWindow3213):=
  hc _ (fun A P ρ=>reservedWindowTrue3213 A P ρ)
#print axioms reservedWindowClosed3213
#print axioms reservedWindowTrue3213
#print axioms reservedWindowProvable3213
end ATG.PAResearch.L3213
