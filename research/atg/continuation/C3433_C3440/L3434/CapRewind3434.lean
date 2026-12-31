import RewPhase3434
namespace ATG.PAResearch.L3434
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

-- Actual finite tape carries represented assignment w in little-endian
-- positions 1..width; origin and final marker both physical trit2.
-- This is a concrete physical invariant, not an assumed SAT result.
def WitnessTape3434(q b n T origin W w width:A.α):Prop:=
  pairAtI M W (cellAtI M q b n T origin J A.zero) (num M 2)∧
  pairAtI M W (cellAtI M q b n T origin J (sc M width)) (num M 2)∧
  (∀p,ltP A p width→
    ((M).bit p w→pairAtI M W (cellAtI M q b n T origin J (sc M p)) (num M 1))∧
    (¬(M).bit p w→pairAtI M W (cellAtI M q b n T origin J (sc M p)) (num M 0)))

include P in
theorem witnessRead3434(q b n T origin W w width p:A.α)
    (hTape:WitnessTape3434 A P q b n T origin W w width)(hp:ltP A p width):
    ∃tr:Nat,tr≤1 ∧ pairAtI M W (cellAtI M q b n T origin J (sc M p)) (num M tr)∧
      (tr=1↔(M).bit p w):=by
  classical
  by_cases hb:(M).bit p w
  · exact ⟨1,by decide,(hTape.2.2 p hp).1 hb,by simp [hb]⟩
  · exact ⟨0,by decide,(hTape.2.2 p hp).2 hb,by simp [hb]⟩

-- Cap check occurs at the following cell after the tested variable.
-- If index len=width, it is sentinel; otherwise actual next bit.
include P in
theorem capRead3434(q b n T origin W w width len:A.α)
    (hTape:WitnessTape3434 A P q b n T origin W w width)(hp:leP A len width):
    ∃tr:Nat,tr≤2∧pairAtI M W (cellAtI M q b n T origin J (sc M len)) (num M tr)∧
      (tr=2↔len=width):=by
  rcases (le_lt_or_eq A C _ _).mp hp with hlt|he
  · obtain ⟨tr,htr,hread,_⟩:=witnessRead3434 A P q b n T origin W w width len hTape hlt
    exact ⟨tr,by omega,hread,⟨fun hh=>by omega,fun hh=>False.elim (((strictPA3085 A P _ _).mpr hlt).2 hh)⟩⟩
  · subst len;exact ⟨2,by decide,hTape.2.1,by simp⟩

-- Actual capcheck finite states, identical hit/seen with selected new
-- cap bit. All other input symbols/work scans unrestricted by cert.
def StdCap3434(raw:List Bool)(q b s rew0 rew1:Nat)(oldCap:Bool):Prop:=
  ∀a tr:Nat,a≤3→tr≤2→
    StdVerifyRow3410 raw q b s a tr (if oldCap || tr==2 then rew1 else rew0) tr 0 1

-- Complete old verifier cap-check + rewind for arbitrary internal
-- variable address len. New cap iff old cap or actual width sentinel.
-- Same genuine trace, fully unchanged candidate, input stationary.
include P in
theorem capRewind3434(raw:List Bool)(q b s rew0 rew1 dst0 dst1:Nat)(oldCap:Bool)
    (hs:s<q)(hr0:rew0<q)(hr1:rew1<q)(hd0:dst0≤q+1)(hd1:dst1≤q+1)
    (n T i origin ip W F w width len:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hEnd:ltP A (A.add (sc M i) len) T)(hWidth:leP A (sc M width) T)(hLen:leP A len width)(hip:leP A ip (sc M n))
    (hTape:WitnessTape3434 A P (num M q) (num M b) n T origin W w width)
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s) ip (sc M len))
    (hCap:StdCap3434 raw q b s rew0 rew1 oldCap)
    (hRew0:StdRew3434 raw q b rew0 dst0)(hRew1:StdRew3434 raw q b rew1 dst1):
    ∃newCap:Bool,(newCap=true↔oldCap=true∨len=width)∧
      EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (A.add (sc M i) len)) W
        (num M (if newCap then dst1 else dst0)) ip A.zero:=by
  have hi:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _)
    (le_trans A C _ _ _ (add_ge_left A (sc M i) len) (lt_le A _ _ hEnd))
  have hHo:leP A (sc M len) T:=by
    obtain ⟨d,hd⟩:=hLen
    apply le_trans A C _ _ _ (show leP A (sc M len) (sc M width) from ?_) hWidth
    rw [scEq3005 A P len,scEq3005 A P width]
    exact ⟨d,by rw [succ_add A C,hd]⟩
  have hLenT:leP A len T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hHo
  have hPayload:∀p,ltP A p len→∃tr:Nat,tr≤1∧pairAtI M W (cellAtI M (num M q) (num M b) n T origin J (sc M p)) (num M tr):=by
    intro p hp
    obtain ⟨tr,ht,hr,_⟩:=witnessRead3434 A P _ _ _ _ _ _ _ _ p hTape (lt_le_trans A C _ _ _ hp hLen)
    exact ⟨tr,ht,hr⟩
  obtain ⟨tr,htr,hRead,hEq⟩:=capRead3434 A P _ _ _ _ _ _ _ _ _ hTape hLen
  let newCap:=oldCap || tr==2
  have hNew:(newCap=true↔oldCap=true∨len=width):=by
    simp [newCap,hEq]
  have hOne:=verifierLeft3426 A P raw q b s (if newCap then rew1 else rew0) tr hs (by split <;> omega)
    n T origin i ip len W F hTrace hi hHo hip (inputSymbolExists3434 A P n ip F hip) hRead hFrame (fun a ha=>hCap a tr ha htr)
  refine ⟨newCap,hNew,?_⟩
  cases hc:newCap
  · simp only [hc,Bool.false_eq_true,if_false] at hOne ⊢
    exact rewindExit3434 A P raw q b rew0 dst0 hr0 hd0 len n T (sc M i) origin W F ip hTrace hRew0 hEnd hLenT hip hPayload hTape.1 hOne
  · simp only [hc,if_true] at hOne ⊢
    exact rewindExit3434 A P raw q b rew1 dst1 hr1 hd1 len n T (sc M i) origin W F ip hTrace hRew1 hEnd hLenT hip hPayload hTape.1 hOne
#print axioms witnessRead3434
#print axioms capRead3434
#print axioms capRewind3434
end ATG.PAResearch.L3434
