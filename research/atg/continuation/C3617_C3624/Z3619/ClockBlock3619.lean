import BlockRun3619
import ClockTick3579
namespace ATG.PAResearch.Z3619
open ATG.PAResearch.Z3611
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3603
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 2500000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem actualClockBlock3619(raw:List Bool)(a0 w0 w1:Nat)
 (q b e R da dc oa oc p n T start ip W F x consumed N:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc (A.mul q (num M 36)))→
   ((M).bit idx p↔WholeBit3531 A P (beta E oa oc (A.mul q (num M 36))) (A.mul q (num M 36)) q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc (A.mul q (num M 36))) p)
 (hRows:SearchCodeRows3407 A P q b e R)(hN:leP A N q)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M interpreterStart3563) ip W H V)
 (ha:a0≤3)(hw0:w0≤2)(hw1:w1≤2)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH3:H (num M 3)=A.zero)(hH4:H (num M 4)=A.succ (A.add x consumed))
 (hSep:V (num M 4) (A.succ (A.add x consumed))=num M 2)(hMarker:V (num M 3) A.zero=num M 2)
 (hLive:V (num M 4) x=num M 1)
 (hZero:∀h,ltP A x h→leP A h (A.add x consumed)→V (num M 4) h=num M 0)
 (hv0:V (num M 0) (H (num M 0))=num M w0)(hv1:V (num M 1) (H (num M 1))=num M w1)
 (hUnary:∀k,ltP A k N→V (num M 4) (A.succ (A.add (A.succ (A.add x consumed)) k))=num M 1)
 (hPay:leP A (blockNow3611 A (tickTime3579 A start consumed) N (beta E oa oc (A.mul N (num M 36)))) T)
 (hClock:OClockRows3579 raw)(hSelect:OStateCheckRows3579 raw)(hSkip:OSkipRows3587 raw):
 Frame3378 A P (num M 2202) (num M 12) n T
 (blockNow3611 A (tickTime3579 A start consumed) N (beta E oa oc (A.mul N (num M 36)))) (num M 229) ip W
 (blockHeads3611 A P H (A.succ (A.add x consumed)) N (beta E oa oc (A.mul N (num M 36))))
 (spentClockV3579 A P V x):=by
 let t:=tickTime3579 A start consumed
 let S:=A.succ (A.add x consumed)
 let U:=spentClockV3579 A P V x
 let HH:=atHead3555 A P (atHead3555 A P H 4 (A.succ S)) 3 (A.succ A.zero)
 have ht:leP A t T:=by
   apply le_trans A C _ _ _ _ hPay
   exact le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
 have h44:num M 4≠num M 3:=by intro h;have h':=numInj2981 A P h;omega
 have h34:num M 3≠num M 4:=Ne.symm h44
 have hf:=actualClockTick3579 A P raw a0 n T start ip W F x consumed H V hTrace hBase ha hInput hIp ht hH4 (by rw [hH3];exact hMarker) hSep hLive hZero hClock
 rw [hH3] at hf
 have hCode':PhysicalExpandedBits3587 A P U (beta E oa oc (A.mul q (num M 36))) p:=by
   simpa [U,spentClockV3579,PhysicalExpandedBits3587,h34] using hCode
 have h0:V (num M 0) (H (num M 0))=num M w0:=hv0
 have h1:V (num M 1) (H (num M 1))=num M w1:=hv1
 have hne:∀i:Nat,i<3→num M i≠num M 3∧num M i≠num M 4:=by
     intro i hi;constructor <;> intro h <;> have he:=numInj2981 A P h <;> omega
 have h0':U (num M 0) (HH (num M 0))=num M w0:=by simpa [U,HH,spentClockV3579,atHead3555,(hne 0 (by decide)).1,(hne 0 (by decide)).2] using h0
 have h1':U (num M 1) (HH (num M 1))=num M w1:=by simpa [U,HH,spentClockV3579,atHead3555,(hne 1 (by decide)).1,(hne 1 (by decide)).2] using h1
 have hu:∀k,ltP A k N→U (num M 4) (A.succ (A.add S k))=num M 1:=by
   intro k hk
   have hx:ltP A x (A.succ (A.add S k)):=lt_le_trans A C _ _ _
     (le_lt_trans A C _ _ _ (add_ge_left A _ _) (lt_self_succ A C _))
     (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _)))
   have hn:A.succ (A.add S k)≠x:=fun h=>lt_irrefl A C _ (h ▸ hx)
   simpa [U,spentClockV3579,hn,S] using hUnary k hk
 have hBlocks:=actualBlockRun3619 A P raw a0 w0 w1 q b e R da dc oa oc p n T t ip W F S N HH U
    ho hb hCode' hRows hN hTrace hf ha hw0 hw1 hInput hIp (by simp [HH,atHead3555]) (by simp [HH,atHead3555,h44]) h0' h1' hu hPay hSelect hSkip
 have he: blockHeads3611 A P HH S N (beta E oa oc (A.mul N (num M 36)))=
    blockHeads3611 A P H S N (beta E oa oc (A.mul N (num M 36))):=by
    funext j;by_cases h3:j=num M 3 <;> by_cases h4:j=num M 4 <;> simp [HH,blockHeads3611,atHead3555,h3,h4]
 rw [he] at hBlocks;exact hBlocks
#print axioms actualClockBlock3619
end ATG.PAResearch.Z3619
