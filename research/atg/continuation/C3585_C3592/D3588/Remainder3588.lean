import RepeatBlocks3580
namespace ATG.PAResearch.D3588
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572 ATG.PAResearch.D3580
open ATG.PAResearch.L3386 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000


-- Packet at the exact end of the r remaining data transitions.
def RemCore3588(K x r q b n T start W S m ip h3 h4:A.α)(parity:Bool):Prop:=
 let row:=A.add (blockRow3580 A start m K) r
 let u:=srcLane3540 A P parity
 let v:=dstLane3556 A P parity
 (M).bit (stateAtI M q b n T row S) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row u (A.succ x)) W∧
 (M).bit (headAtI M q b n T row (num M 1) (A.succ r)) W∧
 (M).bit (headAtI M q b n T row v (A.succ K)) W∧
 (M).bit (headAtI M q b n T row (num M 3) h3) W∧
 (M).bit (headAtI M q b n T row (num M 4) h4) W∧
 RowCells3572 A P q b n T start row W u∧
 RowCells3572 A P q b n T start row W (num M 1)∧
 RowCells3572 A P q b n T start row W (num M 3)∧
 RowCells3572 A P q b n T start row W (num M 4)∧
 twoBits3346 A P W (cellAtI M q b n T row v A.zero)∧
 (∀p,ltP A p K→ oneBits3346 A P W (cellAtI M q b n T row v (A.succ p)))∧
 (∀p,leP A p T→ltP A K p→zeroBits3548 A P W (cellAtI M q b n T row v p))
include P in
theorem unguardDataEcho3588(q b e j:A.α)(parity:Bool)(u:Nat)
 (h:EchoTable3564 A P q b e j [1] u):
 DataEchoTable3572 A P q b e j parity u:=by
 intro a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4 _ _
 exact h 1 (by simp) a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4
include P in
theorem actualRemainder3588(K x r q b n T start e W F j m ip h3 h4:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(tab:BlockTables3580 A P q b e W j parity)
 (hq:ltP A (divState3540 A P j) q)(hDiv:DivRel A x m K r)
 (hTime:leP A (A.add (blockRow3580 A start m K) r) T)(hX:leP A (A.succ x) T)(hM:leP A (A.succ m) T)(hK:leP A (A.succ K) T)
 (hip:leP A ip (sc M n))(hh3:leP A h3 T)(hh4:leP A h4 T)
 (hSource:∀p,ltP A p x→ oneBits3346 A P W (cellAtI M q b n T start (srcLane3540 A P parity) (A.succ p)))
 (hBase:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T start (num M 1) (A.succ p)))
 (hCore:BlockCore3580 A P K q b n T start W (divState3540 A P j) m ip h3 h4 parity):
 RemCore3588 A P K x r q b n T start W (divState3540 A P j) m ip h3 h4 parity:=by
 let row:=blockRow3580 A start m K
 let s0:=A.succ (A.mul m K)
 let z:=A.add row r
 let u:=srcLane3540 A P parity
 let v:=dstLane3556 A P parity
 obtain ⟨hst,hI,hsH,hbH,hdH,h3H,h4H,hKeepS,hKeepB,hKeep3,hKeep4,hdL,hdOne,hdZero⟩:=hCore
 have hx:A.add s0 r=A.succ x:=by
   change A.add (A.succ (A.mul m K)) r=A.succ x
   rw [succ_add A C,←hDiv.1]
 have hS:leP A (A.add s0 r) T:=hx.symm ▸ hX
 have hBP(p:A.α):A.add (sc M A.zero) p=A.succ p:=by rw [scEq3005 A P,succ_add A C,zero_add A C]
 have hB:leP A (A.add (sc M A.zero) r) T:=by
   rw [hBP]
   exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hDiv.2)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hM)
 have hInit:SweepCore3540 A P A.zero r q b n T row W (divState3540 A P j) s0 (sc M A.zero) parity:=by
   unfold SweepCore3540
   simp only [(C).add0]
   refine ⟨hst,hsH,?_,?_⟩
   · rw [scEq3005 A P];exact hbH
   · intro p hp
     have hIndex:ltP A (A.add (A.mul m K) p) x:=by
       rw [hDiv.1]
       exact add_lt_mono_left A C _ _ _ hp
     have hsp:leP A (A.succ (A.add (A.mul m K) p)) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hIndex)
       (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hX)
     have hpm:ltP A p m:=lt_le_trans A C _ _ _ hp (lt_le A _ _ hDiv.2)
     have hbp:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hpm)
       (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hM)
     have hSpos:A.add s0 p=A.succ (A.add (A.mul m K) p):=succ_add A C _ _
     rw [hSpos,hBP]
     exact ⟨(onePair3540 A P _ _).mp ((rowPair3580 A P q b n T start row W u _ (M).one hsp hKeepS).mp ((onePair3540 A P _ _).mpr (hSource _ hIndex))),
       (onePair3540 A P _ _).mp ((rowPair3580 A P q b n T start row W (num M 1) _ (M).one hbp hKeepB).mp ((onePair3540 A P _ _).mpr (hBase _ hpm)))⟩
 obtain ⟨hs,hsH',hbH',_⟩:=actualDivideSweep3540 A P r q b n T row e W F j s0 (sc M A.zero) parity hTrace tab.data hq hTime hS hB hInit
 rw [hx] at hsH'
 rw [hBP] at hbH'
 have hSKeep:=actualDataMovingInterval3572 A P r q b n T row e W F j s0 (sc M A.zero) parity (if parity then 2 else 0) (Or.inl rfl) hTrace tab.data hq hTime hS hB hInit r (le_refl A C _)
 have hBKeep:=actualDataMovingInterval3572 A P r q b n T row e W F j s0 (sc M A.zero) parity 1 (Or.inr rfl) hTrace tab.data hq hTime hS hB hInit r (le_refl A C _)
 have hv:num M (if parity then 0 else 2)=v:=by cases parity <;> rfl
 have hvL:(if parity then 0 else 2)<5:=by cases parity <;> decide
 have hdEcho:=actualDataEchoInterval3572 A P r q b n T row e W F j (A.succ K) ip s0 (sc M A.zero) parity (if parity then 0 else 2) hvL hTrace tab.dataEcho tab.data hq hTime hS hB hInit hK hip (hv.symm ▸ hdH) hI r (le_refl A C _)
 have h3Echo:=actualDataEchoInterval3572 A P r q b n T row e W F j h3 ip s0 (sc M A.zero) parity 3 (by decide) hTrace (unguardDataEcho3588 A P q b e j parity 3 tab.lane3a) tab.data hq hTime hS hB hInit hh3 hip h3H hI r (le_refl A C _)
 have h4Echo:=actualDataEchoInterval3572 A P r q b n T row e W F j h4 ip s0 (sc M A.zero) parity 4 (by decide) hTrace (unguardDataEcho3588 A P q b e j parity 4 tab.lane4a) tab.data hq hTime hS hB hInit hh4 hip h4H hI r (le_refl A C _)
 refine ⟨hs,hdEcho.2.1,hsH',hbH',(by simpa only [hv] using hdEcho.1),h3Echo.1,h4Echo.1,
   rowCellsTrans3572 A P q b n T start row z W u hKeepS hSKeep,
   rowCellsTrans3572 A P q b n T start row z W _ hKeepB hBKeep,
   rowCellsTrans3572 A P q b n T start row z W _ hKeep3 h3Echo.2.2,
   rowCellsTrans3572 A P q b n T start row z W _ hKeep4 h4Echo.2.2,?_,?_,?_⟩
 · obtain ⟨h0,h1⟩:=hdEcho.2.2 A.zero (zero_le A C _)
   rw [hv] at h0 h1
   exact ⟨h0.mp hdL.1,fun hb=>hdL.2 (h1.mpr hb)⟩
 · intro p hp
   have hpt:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hK)
   obtain ⟨h0,h1⟩:=hdEcho.2.2 _ hpt
   rw [hv] at h0 h1
   exact ⟨fun hb=>(hdOne p hp).1 (h0.mpr hb),h1.mp (hdOne p hp).2⟩
 · intro p hp hk
   obtain ⟨h0,h1⟩:=hdEcho.2.2 p hp
   rw [hv] at h0 h1
   exact ⟨fun hb=>(hdZero p hp hk).1 (h0.mpr hb),fun hb=>(hdZero p hp hk).2 (h1.mpr hb)⟩
#print axioms unguardDataEcho3588
#print axioms actualRemainder3588
end ATG.PAResearch.D3588
