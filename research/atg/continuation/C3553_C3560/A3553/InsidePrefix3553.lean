import PrefixRoster3553
import MalformedModes3553
namespace ATG.PAResearch.A3553
open ATG.PAResearch.L3466 ATG.PAResearch.L3458 ATG.PAResearch.L3093
open ATG.PAResearch.A3537 ATG.PAResearch.A3545 ATG.PAResearch.L3253 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3330 ATG.PAResearch.L3370
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3370
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C"=>core_of_literal_PA A P
local notation "E"=>expanded A C
local notation "H"=>expanded_base A C
local notation "B"=>expanded_beta A C
local notation "M"=>actual_PA_words A P
local notation "N"=>num M

-- A represented in-range literal prefix need NOT have a closing token.
-- From its real inside frame, an invalid following token executes the
-- actual reset at the third bit. No whole-clause or whole-raw grammar.
include P in
theorem insideBadAfterPrefix3553(raw:List Bool)(g:GrammarRoster3458 A)
 (initialCap:Bool)(F m start L w width T origin i W:A.α)
 (hRoster:LiteralPrefixGood3553 A P g F m start L)
 (hRange:∀k,ltP A k g.count→ltP A (name3458 A P g k) width)
 (hTrace:PrefixGood3253 A P (N 2202) (N 12) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:ClauseMachine3450 raw 2202 12 fullInside3537)(hRows:StdMalformedModes3553 raw)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N 2202) (N 12) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N 2202) (N 12) (A.mul (N 3) m) T origin i W (N (fullInside3537 false initialCap)) (tokenIp3458 A P (A.succ start)) A.zero)
 (hBudget:leP A (next3_3442 A P (A.add i (A.mul (N 4) L))) T)
 (a0 a1 a2:Nat)(h0:bitSymbol3553 a0)(h1:bitSymbol3553 a1)(h2:bitSymbol3553 a2)
 (hBad:¬(tokenCode3553 a0 a1 a2=1∨tokenCode3553 a0 a1 a2=2∨tokenCode3553 a0 a1 a2=3))
 (hRaw:RawToken3442 A P (A.mul (N 3) m) F (tokenIp3458 A P (A.add start (A.succ (offset3458 A P g g.count)))) a0 a1 a2):
 let r:=A.add i (A.mul (N 4) (offset3458 A P g g.count))
 EchoFrame3426 A P (N 2202) (N 12) (A.mul (N 3) m) T origin (next3_3442 A P r) W (N 228)
  (sc M (sc M (tokenIp3458 A P (A.add start (A.succ (offset3458 A P g g.count)))))) A.zero∧
  (∀j,leP A j (next3_3442 A P r)→¬(M).bit (stateAtI M (N 2202) (N 12) (A.mul (N 3) m) T j (N 2202)) W):=by
 let top:=A.add i (A.mul (N 4) L)
 have hp:leP A top T:=le_trans A C _ _ _ (next3Le3442 A P _) hBudget
 obtain ⟨hit,cap,hf⟩:=literalPrefixFrame3553 A P raw 2202 12 fullInside3537 initialCap g F m start L w width T origin i W g.count
   hRoster (le_refl A C _) hRange hTrace hMachine hWidth hTape hBase hp
 intro r
 have hr:leP A r top:=add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 4) (hRoster.bounded _ (le_refl A C _)))
 have hNext:leP A (next3_3442 A P r) (next3_3442 A P top):=by
   simp only [next3Add3458 A P]
   rw [add_comm A C r (N 3),add_comm A C top (N 3)]
   exact add_mono_left A C _ _ (N 3) hr
 exact invalidModeToken3553 A P raw (.inside hit cap) a0 a1 a2 2 (A.mul (N 3) m) T origin r
   (tokenIp3458 A P (A.add start (A.succ (offset3458 A P g g.count)))) A.zero W F
   hTrace hRows (le_trans A C _ _ _ hNext hBudget) (zero_le A C _) h0 h1 h2 (by decide) hBad hRaw hTape.1 hf

#print axioms insideBadAfterPrefix3553
end ATG.PAResearch.A3553
