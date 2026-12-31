import RepeatSyntax3580
namespace ATG.PAResearch.D3580
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572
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


-- One actual code-table packet; all entries are row selected equalities.
structure BlockTables3580(q b e W j:A.α)(parity:Bool):Prop where
 data : DataTable3540 A P q b e W j parity
 dataEcho : DataEchoTable3572 A P q b e j parity (if parity then 0 else 2)
 blockEnd : EndBlockTable3556 A P q b e W (divState3540 A P j) (roundState3564 A P j 2) true parity
 srcEnd : MarkerEchoTable3572 A P q b e j 1 (if parity then 2 else 0)
 back : BackTable3548 A P q b e W (roundState3564 A P j 2)
 exitTable : BackExitTable3548 A P q b e W (roundState3564 A P j 2) (divState3540 A P j) false parity
 srcBack : EchoTable3564 A P q b e j [2] (if parity then 2 else 0)
 dstBack : EchoTable3564 A P q b e j [2] (if parity then 0 else 2)
 lane3a : EchoTable3564 A P q b e j [1] 3
 lane3b : EchoTable3564 A P q b e j [2] 3
 lane4a : EchoTable3564 A P q b e j [1] 4
 lane4b : EchoTable3564 A P q b e j [2] 4
include P in
theorem rowPair3580(q b n T a z W u p v:A.α)
 (hp:leP A p T)(h:RowCells3572 A P q b n T a z W u):
 pairAtI M W (cellAtI M q b n T a u p) v↔pairAtI M W (cellAtI M q b n T z u p) v:=by
 obtain ⟨h0,h1⟩:=h p hp
 unfold pairAtI
 rw [h0,h1]
include P in
theorem blockAdvance3580(k K x q b n T start e W F j m ip h3 h4:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(tab:BlockTables3580 A P q b e W j parity)
 (hq:ltP A (divState3540 A P j) q)(hqB:ltP A (roundState3564 A P j 2) q)
 (hk:ltP A k K)(hDiv:leP A (A.mul m K) x)
 (hTime:leP A (blockRow3580 A start m K) T)(hX:leP A (A.succ x) T)(hM:leP A (A.succ m) T)(hK:leP A (A.succ K) T)
 (hip:leP A ip (sc M n))(hh3:leP A h3 T)(hh4:leP A h4 T)
 (hSource:∀p,ltP A p x→ oneBits3346 A P W (cellAtI M q b n T start (srcLane3540 A P parity) (A.succ p)))
 (hBase:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T start (num M 1) (A.succ p)))
 (hLeft:twoBits3346 A P W (cellAtI M q b n T start (num M 1) A.zero))
 (hRight:twoBits3346 A P W (cellAtI M q b n T start (num M 1) (A.succ m)))
 (hCore:BlockCore3580 A P k q b n T start W (divState3540 A P j) m ip h3 h4 parity):
 BlockCore3580 A P (A.succ k) q b n T start W (divState3540 A P j) m ip h3 h4 parity:=by
 let row:=blockRow3580 A start m k
 let s0:=A.succ (A.mul m k)
 let u:=srcLane3540 A P parity
 let v:=dstLane3556 A P parity
 obtain ⟨hst,hI,hsH,hbH,hdH,h3H,h4H,hKeepS,hKeepB,hKeep3,hKeep4,hdL,hdOne,hdZero⟩:=hCore
 have hk':leP A (A.succ k) K:=(succ_le_lt A C _ _).mpr hk
 have hTime':leP A (blockRow3580 A start m (A.succ k)) T:=le_trans A C _ _ _
   (add_mono_left A C _ _ start (mul_mono_left A C _ _ (blockStride3580 A m) hk')) hTime
 rw [blockRowSucc3580 A P] at hTime'
 have hSK:leP A (A.mul m (A.succ k)) x:=le_trans A C _ _ _ (mul_mono_left A C _ _ m hk') hDiv
 have hS:leP A (A.add s0 m) T:=by
   change leP A (A.add (A.succ (A.mul m k)) m) T
   rw [blockSrcSucc3580 A P]
   exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr hSK)) hX
 have hD:leP A (sc M (A.succ k)) T:=by
   rw [scEq3005 A P]
   exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr hk')) hK
 have hInit:SweepCore3540 A P A.zero m q b n T row W (divState3540 A P j) s0 (sc M A.zero) parity:=by
   unfold SweepCore3540
   simp only [(C).add0]
   refine ⟨hst,hsH,?_,?_⟩
   · rw [scEq3005 A P];exact hbH
   · intro p hp
     have hIndex:=blockDataIndex3580 A P m k K x p hk hp hDiv
     have hsp:leP A (A.succ (A.add (A.mul m k) p)) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hIndex)
       (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hX)
     have hbp:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
       (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hM)
     have hSpos:A.add s0 p=A.succ (A.add (A.mul m k) p):=succ_add A C _ _
     have hBpos:A.add (sc M A.zero) p=A.succ p:=by rw [scEq3005 A P,succ_add A C,zero_add A C]
     rw [hSpos,hBpos]
     exact ⟨(onePair3540 A P _ _).mp ((rowPair3580 A P q b n T start row W u _ (M).one hsp hKeepS).mp ((onePair3540 A P _ _).mpr (hSource _ hIndex))),
       (onePair3540 A P _ _).mp ((rowPair3580 A P q b n T start row W (num M 1) _ (M).one hbp hKeepB).mp ((onePair3540 A P _ _).mpr (hBase _ hp)))⟩
 have hL:twoBits3346 A P W (cellAtI M q b n T row (num M 1) A.zero):=by
   obtain ⟨h0,h1⟩:=hKeepB A.zero (zero_le A C _)
   exact ⟨h0.mp hLeft.1,fun hb=>hLeft.2 (h1.mpr hb)⟩
 have hR:twoBits3346 A P W (cellAtI M q b n T row (num M 1) (A.succ m)):=by
   obtain ⟨h0,h1⟩:=hKeepB _ hM
   exact ⟨h0.mp hRight.1,fun hb=>hRight.2 (h1.mpr hb)⟩
 obtain ⟨hst',hsH',hbH',hdH',hI',hSrc,hBase',hWrite,hDst⟩:=
   actualFullBlock3572 A P q b n T row e W F j s0 m k ip parity hTrace tab.data tab.dataEcho tab.blockEnd tab.srcEnd tab.back tab.exitTable tab.srcBack tab.dstBack hq hqB hTime' hS hM hD hip hInit hL hR hdH hI
 obtain ⟨h3H',h3Keep⟩:=actualFullBlockUnchanged3572 A P q b n T row e W F j s0 m k ip parity hTrace tab.data tab.dataEcho tab.blockEnd tab.srcEnd tab.back tab.exitTable tab.srcBack tab.dstBack hq hqB hTime' hS hM hD hip hInit hL hR hdH hI 3 (by decide) h3 hh3 tab.lane3a tab.lane3b h3H
 obtain ⟨h4H',h4Keep⟩:=actualFullBlockUnchanged3572 A P q b n T row e W F j s0 m k ip parity hTrace tab.data tab.dataEcho tab.blockEnd tab.srcEnd tab.back tab.exitTable tab.srcBack tab.dstBack hq hqB hTime' hS hM hD hip hInit hL hR hdH hI 4 (by decide) h4 hh4 tab.lane4a tab.lane4b h4H
 unfold BlockCore3580
 rw [blockRowSucc3580 A P,←blockSrcSucc3580 A P,←scEq3005 A P A.zero,←scEq3005 A P (A.succ k)]
 refine ⟨hst',hI',hsH',hbH',hdH',h3H',h4H',rowCellsTrans3572 A P q b n T start row _ W _ hKeepS hSrc,
   rowCellsTrans3572 A P q b n T start row _ W _ hKeepB hBase',
   rowCellsTrans3572 A P q b n T start row _ W _ hKeep3 h3Keep,
   rowCellsTrans3572 A P q b n T start row _ W _ hKeep4 h4Keep,?_,?_,?_⟩
 · obtain ⟨h0,h1⟩:=hDst A.zero (zero_le A C _) (Ne.symm ((C).noZero k))
   exact ⟨h0.mp hdL.1,fun hb=>hdL.2 (h1.mpr hb)⟩
 · intro p hp
   rcases (lt_succ_cases A C p k).mp hp with hlt|he
   · have hpt:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hlt)
       (le_trans A C _ _ _ (lt_le A _ _ hk) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hK))
     have hne:A.succ p≠A.succ k:=fun he=>lt_not_le A C _ _ hlt ((C).inj _ _ he ▸ le_refl A C _)
     obtain ⟨h0,h1⟩:=hDst _ hpt hne
     exact ⟨fun hb=>(hdOne p hlt).1 (h0.mpr hb),h1.mp (hdOne p hlt).2⟩
   · subst p;exact (onePair3540 A P _ _).mp hWrite
 · intro p hp hlt
   have hkp:ltP A k p:=lt_le_trans A C _ _ _ (lt_self_succ A C k) (lt_le A _ _ hlt)
   have hne:p≠A.succ k:=fun he=>lt_not_le A C _ _ hlt (he ▸ le_refl A C _)
   obtain ⟨h0,h1⟩:=hDst p hp hne
   exact ⟨fun hb=>(hdZero p hp hkp).1 (h0.mpr hb),fun hb=>(hdZero p hp hkp).2 (h1.mpr hb)⟩
#print axioms rowPair3580
#print axioms blockAdvance3580

include P in
theorem blockInitial3580(q b n T start W S m ip h3 h4:A.α)(parity:Bool)
 (hst:(M).bit (stateAtI M q b n T start S) W)
 (hI:(M).bit (inputAtI M q b n T start ip) W)
 (hsH:(M).bit (headAtI M q b n T start (srcLane3540 A P parity) (A.succ A.zero)) W)
 (hbH:(M).bit (headAtI M q b n T start (num M 1) (A.succ A.zero)) W)
 (hdH:(M).bit (headAtI M q b n T start (dstLane3556 A P parity) (A.succ A.zero)) W)
 (h3H:(M).bit (headAtI M q b n T start (num M 3) h3) W)
 (h4H:(M).bit (headAtI M q b n T start (num M 4) h4) W)
 (hdL:twoBits3346 A P W (cellAtI M q b n T start (dstLane3556 A P parity) A.zero))
 (hdZ:∀p,leP A p T→ltP A A.zero p→zeroBits3548 A P W (cellAtI M q b n T start (dstLane3556 A P parity) p)):
 BlockCore3580 A P A.zero q b n T start W S m ip h3 h4 parity:=by
 unfold BlockCore3580 blockRow3580
 rw [(C).mul0,(C).add0,(C).mul0]
 exact ⟨hst,hI,hsH,hbH,hdH,h3H,h4H,fun _ _=>⟨Iff.rfl,Iff.rfl⟩,fun _ _=>⟨Iff.rfl,Iff.rfl⟩,
   fun _ _=>⟨Iff.rfl,Iff.rfl⟩,fun _ _=>⟨Iff.rfl,Iff.rfl⟩,hdL,fun p hp=>False.elim (not_lt_zero A C p hp),hdZ⟩
include P in
theorem actualRepeatedBlocks3580(K x q b n T start e W F j m ip h3 h4:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(tab:BlockTables3580 A P q b e W j parity)
 (hq:ltP A (divState3540 A P j) q)(hqB:ltP A (roundState3564 A P j 2) q)
 (hDiv:leP A (A.mul m K) x)
 (hTime:leP A (blockRow3580 A start m K) T)(hX:leP A (A.succ x) T)(hM:leP A (A.succ m) T)(hK:leP A (A.succ K) T)
 (hip:leP A ip (sc M n))(hh3:leP A h3 T)(hh4:leP A h4 T)
 (hSource:∀p,ltP A p x→ oneBits3346 A P W (cellAtI M q b n T start (srcLane3540 A P parity) (A.succ p)))
 (hBase:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T start (num M 1) (A.succ p)))
 (hLeft:twoBits3346 A P W (cellAtI M q b n T start (num M 1) A.zero))
 (hRight:twoBits3346 A P W (cellAtI M q b n T start (num M 1) (A.succ m)))
 (hInit:BlockCore3580 A P A.zero q b n T start W (divState3540 A P j) m ip h3 h4 parity):
 ∀k,leP A k K→BlockCore3580 A P k q b n T start W (divState3540 A P j) m ip h3 h4 parity:=by
 let ρ:=blockEnv3580 A K q b n T start W (divState3540 A P j) m ip h3 h4
 have hb:feval E (Arithmetic.push A.zero ρ) (blockD3580 parity):=
   (blockCoreExact3580 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hInit)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (blockD3580 parity)):
   feval E (Arithmetic.push (A.succ k) ρ) (blockD3580 parity):=by
   apply (blockCoreExact3580 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k K:=(succ_le_lt A C _ _).mp hle
   exact blockAdvance3580 A P k K x q b n T start e W F j m ip h3 h4 parity hTrace tab hq hqB hlt hDiv hTime hX hM hK hip hh3 hh4 hSource hBase hLeft hRight
     ((blockCoreExact3580 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 intro k hk
 exact (blockCoreExact3580 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C (blockD3580 parity) ρ hb hs k) hk
#print axioms blockInitial3580
#print axioms actualRepeatedBlocks3580
end ATG.PAResearch.D3580
