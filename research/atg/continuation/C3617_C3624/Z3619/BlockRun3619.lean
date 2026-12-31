import OneBlock3619
import BlockInduct3619
import StateCheck3579
namespace ATG.PAResearch.Z3619
open ATG.PAResearch.Z3611
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3603
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta feval push)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem actualBlockRun3619(raw:List Bool)(a0 w0 w1:Nat)
 (q b e R da dc oa oc p n T start ip W F S N:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc (A.mul q (num M 36)))→
   ((M).bit idx p↔WholeBit3531 A P (beta E oa oc (A.mul q (num M 36))) (A.mul q (num M 36)) q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc (A.mul q (num M 36))) p)
 (hRows:SearchCodeRows3407 A P q b e R)
 (hN:leP A N q)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M 229) ip W H V)
 (ha:a0≤3)(hw0:w0≤2)(hw1:w1≤2)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH3:H (num M 3)=A.succ A.zero)(hH4:H (num M 4)=A.succ S)
 (hv0:V (num M 0) (H (num M 0))=num M w0)(hv1:V (num M 1) (H (num M 1))=num M w1)
 (hUnary:∀k,ltP A k N→V (num M 4) (A.succ (A.add S k))=num M 1)
 (hFinal:leP A (blockNow3611 A start N (beta E oa oc (A.mul N (num M 36)))) T)
 (hSelect:OStateCheckRows3579 raw)(hSkip:OSkipRows3587 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (blockNow3611 A start N (beta E oa oc (A.mul N (num M 36))))
  (num M 229) ip W (blockHeads3611 A P H S N (beta E oa oc (A.mul N (num M 36)))) V:=by

 have hPay:∀k,leP A k N→leP A (blockNow3611 A start k (beta E oa oc (A.mul k (num M 36)))) T:=
   fun k hk=>blockPaidMono3619 A P q da dc oa oc start N k T ho hN hk hFinal
 have hz:beta E oa oc (A.mul A.zero (num M 36))=A.zero:=by rw [zero_mul A C];exact ho.1
 have hStart:leP A start T:=by simpa [hz,blockNow3611,(C).add0] using hPay A.zero (zero_le A C N)
 have hShape:=hTrace.shape start hStart
 apply blockInternalInduct3619 A P (num M 2202) (num M 12) n T start W ip oa oc S N H V hBase hShape hz hH3 hH4
 intro k hk hf
 exact actualOneBlock3619 A P raw a0 w0 w1 q b e R da dc oa oc p n T start ip W F S k H V
   ho hb hCode hRows (lt_le_trans A C _ _ _ hk hN) hTrace hf ha hw0 hw1 hInput hIp hv0 hv1
   (hUnary k hk) (hPay _ ((succ_le_lt A C _ _).mpr hk)) hSelect hSkip
#print axioms actualBlockRun3619
end ATG.PAResearch.Z3619
