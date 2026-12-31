import PrefixPacket3515
namespace ATG.PAResearch.Z3515
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395 ATG.PAResearch.A3401 ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.D3444 ATG.PAResearch.D3460 ATG.PAResearch.Z3507 ATG.PAResearch.ROOT3511 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3455 ATG.PAResearch.A3377
open ATG.PAResearch.A3409 ATG.PAResearch.ROOT3439 ATG.PAResearch.L2581
open ATG.TwoSorted PaperI.NativeFormula
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem gridHorizon3515(call i T Tw:A.α)(hi:ltP A i T)
 (hpaid:leP A (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P T) T)) Tw):
 leP A (gridEnd3452 A P (A.succ (A.succ i))) Tw:=by
 let x:=A.add T (num M 2)
 have hx:leP A (oneA A) x:=by
   rw [show oneA A=num M 1 from (zero_add A C _).symm]
   exact le_trans A C _ _ _ (numMono2965 A P 1 2 (by decide)) (add_ge_right A C _ _)
 have hc:leP A (A.succ (A.succ i)) x:=by
   apply le_trans A C _ _ _ (ATG.PAResearch.A3417.succMono A P _ _ ((succ_le_lt A C _ _).mpr hi))
   have he:A.succ T=A.add T (num M 1):=by rw [show num M 1=oneA A from zero_add A C _,add_one A C]
   rw [he];exact add_mono_left A C _ _ _ (numMono2965 A P 1 2 (by decide))
 have hg:=gridScale3511 A P _ x hc hx
 have hcost:leP A (gridEnd3452 A P (A.succ (A.succ i))) (macroCost3511 A P T):=
   le_trans A C _ _ _ hg (mulMonoRight3479 A P _ _ _ (numMono2965 A P 16 1000 (by decide)))
 have hT:leP A (oneA A) T:=le_trans A C _ _ _ (ATG.PAResearch.A3417.succMono A P _ _ (zero_le A C i)) ((succ_le_lt A C _ _).mpr hi)
 have hm:=mul_mono_left A C _ _ (macroCost3511 A P T) hT
 change leP A (A.mul (macroCost3511 A P T) (A.succ A.zero)) (A.mul (macroCost3511 A P T) T) at hm; rw [mul_one A C] at hm
 exact le_trans A C _ _ _ hcost (le_trans A C _ _ _ hm (le_trans A C _ _ _ (add_ge_right A C _ _) hpaid))

include P in
theorem repack3515(q b n T Z nw Tw W mx call out K U r a B i row s h:A.α)(side:Fin 3)(V:A.α→A.α→A.α)
 (hf0:ClearFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) nw Tw call (num M 67) (A.succ nw)
   (A.succ mx) mx K U r a B out W)
 (hrow:leP A row Tw)(hcall:leP A call row)
 (hbudget:leP A row (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P T) i)))
 (hs:ltP A s q)(hh:leP A h (A.succ n))(hsb:(M).bit (stateAtI M q b n T i s) Z)
 (hhb:(M).bit (inputAtI M q b n T i h) Z)
 (hgrid:GridMatches3452 A P q b n T i Z (A.succ i) (V (num M 0)))
 (hEnd:leP A (gridEnd3452 A P (A.succ i)) Tw)
 (hq:∀p,V (num M 1) p=ClearV A P mx K U r a B (num M 1) p)
 (hside:VirtualSide3444 A n h side.val)
 (hf:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) nw Tw row
     (coreOrdinal3468 A P q s side.val 1 0) (A.succ nw) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h)) V)
 (hout:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) nw Tw row out) W)
 (hbits:∀j,ltP A j out→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) nw Tw call j) W↔
     (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) nw Tw row j) W)):
 MacroPacket3507 A P q b n T Z (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) nw Tw W mx call out (macroCost3511 A P T) i row s h:=by
 have hgp:=frameGridPacked3507 A P q b n T i Z _ _ nw Tw row W (A.succ i) _ _ _ V hEnd hgrid hf
 have hsame:∀p,leP A p Tw→SameCell3460 A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) nw Tw call row (num M 1) p W:=by
   intro p hp
   have h0:=(hf0.1.2.2 (num M 1) (numeralLt A P 1 2 (by decide))).2.2 p hp
   have h1:=(hf.2.2 (num M 1) (numeralLt A P 1 2 (by decide))).2.2 p hp
   rw [hq p] at h1
   exact pairBitsSame3468 A P W _ _ _ h0 h1
 have h0:=hf.2.2 A.zero (numeralLt A P 0 2 (by decide))
 have h1:=hf.2.2 (num M 1) (numeralLt A P 1 2 (by decide))
 have hpose:MacroPose3507 A P q n (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) nw Tw W mx out row s h side.val:=by
   refine ⟨hside,?_,hf.1,hf.2.1,?_,?_,hout⟩
   · simpa [cursorHeads3468,nOneNe A P] using h1.1
   · simpa [cursorHeads3468] using h0.2.1
   · simpa [cursorHeads3468,nOneNe A P] using h1.2.1
 exact ⟨hrow,hcall,hbudget,hs,hh,hsb,hhb,hgp,hsame,hbits,⟨side,hpose⟩⟩

#print axioms gridHorizon3515
#print axioms repack3515
end ATG.PAResearch.Z3515
