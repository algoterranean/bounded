import SkipLayoutBundle3603
import HistoricalSkip3587
namespace ATG.PAResearch.Z3603
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
noncomputable def sourceAt3603(r:A.α)(j:Nat):A.α:=A.add r (num M j)
noncomputable def sourceDs3603(q da dc r:A.α)(j:Nat):A.α:=unaryDest3531 A q (beta E da dc (sourceAt3603 A P r j))
include P in
theorem sourceAtSucc3603(r:A.α)(j:Nat):sourceAt3603 A P r (j+1)=A.succ (sourceAt3603 A P r j):=by
 unfold sourceAt3603;rw [numSucc2973 A P,(C).addS]
include P in
theorem sourceAtZero3603(r:A.α):sourceAt3603 A P r 0=r:=by
 change A.add r A.zero=r;exact (C).add0 _
include P in
theorem skipChainOffset3603(q da dc oa oc count r:A.α)(N:Nat)
 (ho:Offsets3523 A P da dc q count oa oc)(hRange:∀j,j<N→ltP A (sourceAt3603 A P r j) count):
 ∀j,j≤N→skipChainPos3587 A P (A.succ (beta E oa oc r)) (sourceDs3603 A P q da dc r) j=
   A.succ (beta E oa oc (sourceAt3603 A P r j)):=by
 intro j;induction j with
 |zero=>intro hj;change A.succ (beta E oa oc r)=_;rw [sourceAtZero3603 A P]
 |succ j ih=>
   intro hj
   change skipEnd3587 A P (skipChainPos3587 A P (A.succ (beta E oa oc r)) (sourceDs3603 A P q da dc r) j) (sourceDs3603 A P q da dc r j)=_
   rw [ih (by omega),sourceDs3603,physicalOffsetAdvance3587 A P q da dc oa oc count (sourceAt3603 A P r j) ho (hRange j (by omega)),sourceAtSucc3603 A P]
-- Actual historical block/target skip directly from the original expanded
-- code and its represented offsets: no supplied local row-layout bundle.
include P in
theorem actualExpandedSkip3603(raw:List Bool)(a0:Nat)(block:Bool)(left:Nat)
 (q b e R da dc oa oc p r n T start ip W F:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc (A.mul q (num M 36)))→
   ((M).bit idx p↔WholeBit3531 A P (beta E oa oc (A.mul q (num M 36))) (A.mul q (num M 36)) q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc (A.mul q (num M 36))) p)
 (hRows:SearchCodeRows3407 A P q b e R)
 (hRange:∀j,j<left→ltP A (sourceAt3603 A P r j) (A.mul q (num M 36)))
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M (skipId3587 block left 0)) ip W H0 V)
 (ha:a0≤3)(hleft:0<left)(hmax:left≤(if block then 36 else 35))
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH:H0 (num M 3)=A.succ (beta E oa oc r))
 (hEnd:leP A (skipChainPos3587 A P start (sourceDs3603 A P q da dc r) left) T)
 (hRaw:OSkipRows3587 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (skipChainPos3587 A P start (sourceDs3603 A P q da dc r) left)
  (num M (if block then stateCheck3579 else selectedTag3579)) ip W
  (atHead3555 A P (atHead3555 A P H0 3 (A.succ (beta E oa oc (sourceAt3603 A P r left)))) 4
    (if block then A.succ (H0 (num M 4)) else H0 (num M 4))) V:=by
 let ds:=sourceDs3603 A P q da dc r
 let tu:=fun j=>tagHi3603 A q (beta E da dc (sourceAt3603 A P r j))
 let tv:=fun j=>tagLo3603 A q (beta E da dc (sourceAt3603 A P r j))
 let uu:=fun j=>actionHi3603 A P q b e (sourceAt3603 A P r j)
 let vv:=fun j=>actionLo3603 A P q b e (sourceAt3603 A P r j)
 have off:=skipChainOffset3603 A P q da dc oa oc (A.mul q (num M 36)) r left ho hRange
 have hLayout:∀j,j<left→SkipRowLayout3587 A P V (skipChainPos3587 A P (A.succ (beta E oa oc r)) ds j) (ds j) (tu j) (tv j) (uu j) (vv j):=by
   intro j hj
   change SkipRowLayout3587 A P V (skipChainPos3587 A P (A.succ (beta E oa oc r)) (sourceDs3603 A P q da dc r) j) _ _ _ _ _
   rw [off j (by omega)]
   exact actualSkipLayout3603 A P V q b e R da dc oa oc p (sourceAt3603 A P r j) ho hb hCode hRows (hRange j hj)
 have hf:=actualHistoricalSkip3587 A P raw a0 block left tu tv uu vv ds n T start ip W F (A.succ (beta E oa oc r)) H0 V
   hTrace hBase ha hleft hmax hInput hIp hH hEnd hLayout hRaw
 have he:skipChainPos3587 A P (A.succ (beta E oa oc r)) ds left=A.succ (beta E oa oc (sourceAt3603 A P r left)):=off left (by omega)
 rw [he] at hf;exact hf
#print axioms sourceAtSucc3603
#print axioms sourceAtZero3603
#print axioms skipChainOffset3603
#print axioms actualExpandedSkip3603
end ATG.PAResearch.Z3603
