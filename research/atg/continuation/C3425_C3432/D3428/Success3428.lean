import ReadbackSyntax3428
import ReadbackUnique3428
import PAPrefix3323
namespace ATG.PAResearch.D3428
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404 ATG.PAResearch.D3412 ATG.PAResearch.D3420 ATG.PAResearch.Z3323
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open Arithmetic (feval)
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem positiveSearchReceiptSound3428(q b n T e W F l v:A.α)
    (h:feval E (receiptEnv3428 A q b n T e W F l v) positiveSearchReceiptD3428):
    OrdinarySatI M F:=by
  have val:=((positiveSearchReceiptExact3428 A P q b n T e W F l v).mp h).2.2
  exact (numeric_sat_exact A P F).mp ⟨v,val⟩

-- Same actual machine/history input: a malicious or inaccurate output
-- cannot be replaced by a different satisfying assignment in the receipt.
include P in
theorem positiveReceiptFunctional3428(q b n T Z e W V F l w l' w':A.α)
    (h:feval E (receiptEnv3428 A q b n T e W F l w) positiveSearchReceiptD3428)
    (h':feval E (receiptEnv3428 A q b n Z e V F l' w') positiveSearchReceiptD3428):
    Z=T∧l=l'∧w=w':=by
  obtain ⟨hW,R,_⟩:=(positiveSearchReceiptExact3428 A P q b n T e W F l w).mp h
  obtain ⟨hV,S,_⟩:=(positiveSearchReceiptExact3428 A P q b n Z e V F l' w').mp h'
  obtain ⟨ht,_,hl,hw⟩:=searchPayloadFunctional3428 A P q b n T Z e W V F l w l' w' true true hW hV R S
  exact ⟨ht,hl,hw⟩

-- A genuine positive terminal at the end of an actual padded history,
-- with independently checked complete output, yields a true first
-- terminal receipt with that SAME marked witness. No arbitrary
-- terminal guarantee or correct arbitrary program is presumed.
include P in
theorem positiveReceiptClip3428(q b n T e U F l w:A.α)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e U F) (validNativeTraceFormula .search))
    (hyes:(M).bit (sStateAt M q b n T T q) U)
    (R:SearchReadback3428 A P q b n T T U l w)
    (hVal:Check A P rawCheckD (rawEnv A F w)):
    ∃Z V,ltP A A.zero Z∧leP A Z T∧
      feval E (receiptEnv3428 A q b n Z e V F l w) positiveSearchReceiptD3428∧
      SearchCropGrid3420 A P q b n T Z U V:=by
  have hp:=prefixFromSearchTrace3420 A P q b n T e U F h
  rcases firstChoicePayload3428 A P q b n T e U F h with hall|⟨Z,sg,V,l',w',hpos,hZ,hV,S,RV,RU⟩
  · exact False.elim ((hall T (le_refl A C _)).1 hyes)
  · let s:=if sg then q else sc M q
    have hq:leP A q (sc M q):=add_ge_left A _ _
    have hs:leP A s (sc M q):=by cases sg;exact le_refl A C _;exact hq
    have ht:leP A q s:=by cases sg;exact hq;exact le_refl A C _
    have hf: (M).bit (sStateAt M q b n Z Z s) V:=
      ((firstSearchRecordExact3420 A P q b n Z e V F sg).mp hV).2.2
    have hflag:=((S.rows Z (le_refl A C _)).state s hs).mp hf
    obtain ⟨d,hd⟩:=hZ
    have hEnd:leP A (A.add Z d) T:=by rw [hd];exact le_refl A C _
    have Rtail:=readbackFrozen3428 A P q b n T e U F Z d s l' w' hp hEnd ht hs hflag RU
    rw [hd] at Rtail
    have hsTail:=searchFrozenTail3412 A P q b n T e U F Z d s hp hEnd ht hs hflag s (searchStateBound3404 A P q n T s hs)
    have hstate:(M).bit (sStateAt M q b n T (A.add Z d) s) U:=hsTail.mp hflag
    rw [hd] at hstate
    obtain ⟨z,hz,hhot⟩:=(hp.shape T (le_refl A C _)).1
    have he:s=q:=((hhot s hs).mp hstate).trans ((hhot q hq).mp hyes).symm
    have hsg:sg=true:=by
      cases sg
      · have he':sc M q=q:=he
        rw [scEq3005 A P] at he'
        have hh:=lt_self_succ A C q;rw [he'] at hh;exact False.elim (lt_irrefl A C q hh)
      · rfl
    have hEq:=searchReadbackUnique3428 A P q b n T T U l w l' w' (hp.shape T (le_refl A C _)).2.2.2 R Rtail
    obtain ⟨hl,hw⟩:=hEq
    subst l';subst w';subst sg
    exact ⟨Z,V,hpos,⟨d,hd⟩,(positiveSearchReceiptExact3428 A P q b n Z e V F l w).mpr ⟨hV,RV,hVal⟩,S⟩

-- Conditional correctness of the real output when each actual emitted
-- bit obeys the semantic zero-child rule for that same readback word.
include P in
theorem positiveReceiptGreedy3428(q b n T e W F l v:A.α)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (firstSearchRecord3420 true))
    (R:SearchReadback3428 A P q b n T T W l v)
    (hwidth:∀w,Check A P rawCheckD (rawEnv A F w)→(M).length w=A.succ l)
    (hSat:NumericSat A P F)
    (hchoice:∀j,ltP A j l→((M).bit (sOutBit M q b n T T j) W↔¬ZeroChild3323 A P F v j)):
    feval E (receiptEnv3428 A q b n T e W F l v) positiveSearchReceiptD3428:=by
  have hv:=greedy_marked_endpoint3323 A P F v l R.len hwidth hSat
    (fun j hj=>(R.bits j hj).trans (hchoice j hj))
  exact (positiveSearchReceiptExact3428 A P q b n T e W F l v).mpr ⟨h,R,hv⟩

#print axioms positiveSearchReceiptSound3428
#print axioms positiveReceiptFunctional3428
#print axioms positiveReceiptClip3428
#print axioms positiveReceiptGreedy3428
end ATG.PAResearch.D3428
