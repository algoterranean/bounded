import Remainder3588
import GuardTail3588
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


include P in
theorem rowOne3588(q b n T a z W u p:A.α)(hp:leP A p T)
 (h:RowCells3572 A P q b n T a z W u)
 (hb:oneBits3346 A P W (cellAtI M q b n T a u p)):
 oneBits3346 A P W (cellAtI M q b n T z u p):=
 (onePair3540 A P _ _).mp ((rowPair3580 A P q b n T a z W u p (M).one hp h).mp ((onePair3540 A P _ _).mpr hb))
include P in
theorem rowTwo3588(q b n T a z W u p:A.α)(hp:leP A p T)
 (h:RowCells3572 A P q b n T a z W u)
 (hb:twoBits3346 A P W (cellAtI M q b n T a u p)):
 twoBits3346 A P W (cellAtI M q b n T z u p):=by
 obtain ⟨h0,h1⟩:=h p hp
 exact ⟨h0.mp hb.1,fun hv=>hb.2 (h1.mpr hv)⟩
include P in
theorem rowZero3588(q b n T a z W u p:A.α)(hp:leP A p T)
 (h:RowCells3572 A P q b n T a z W u)
 (hb:zeroBits3548 A P W (cellAtI M q b n T a u p)):
 zeroBits3548 A P W (cellAtI M q b n T z u p):=
 (zeroPair3548 A P _ _).mp ((rowPair3580 A P q b n T a z W u p A.zero hp h).mp ((zeroPair3548 A P _ _).mpr hb))

structure TailTables3588(q b e W j D:A.α)(parity:Bool):Prop where
 shortEnd : EndBlockTable3556 A P q b e W (divState3540 A P j) (roundState3564 A P j 3) false parity
 shortSrc : ShortEchoTable3588 A P q b e j parity (if parity then 2 else 0)
 partialBack : BackTable3548 A P q b e W (roundState3564 A P j 3)
 partialSrc : BaseDataEchoTable3588 A P q b e j 3 (if parity then 2 else 0)
 partialExit : BackExitTable3548 A P q b e W (roundState3564 A P j 3) (roundState3564 A P j 4) true parity
 partialDst : EchoTable3564 A P q b e j [3] (if parity then 0 else 2)
 partial3 : EchoTable3564 A P q b e j [3] 3
 partial4 : EchoTable3564 A P q b e j [3] 4
 wipe : WipeTable3548 A P q b e W (roundState3564 A P j 4) parity
 wipeExit : WipeExitTable3556 A P q b e W (roundState3564 A P j 4) (roundState3564 A P j 5) parity
 wipeBase : EchoTable3564 A P q b e j [4] 1
 wipeDst : EchoTable3564 A P q b e j [4] (if parity then 0 else 2)
 wipe3 : EchoTable3564 A P q b e j [4] 3
 wipe4 : EchoTable3564 A P q b e j [4] 4
 destBack : DestBackTable3556 A P q b e W (roundState3564 A P j 5) parity
 destExit : DestExitTable3556 A P q b e W (roundState3564 A P j 5) D parity
 destBase : EchoTable3564 A P q b e j [5] 1
 destSrc : EchoTable3564 A P q b e j [5] (if parity then 2 else 0)
 dest3 : EchoTable3564 A P q b e j [5] 3
 dest4 : EchoTable3564 A P q b e j [5] 4

-- At wipe entry: source right marker erased, quotient already marked.
def WipeReady3588(K x q b n T original row W S ip h3 h4:A.α)(parity:Bool):Prop:=
 let u:=srcLane3540 A P parity
 let v:=dstLane3556 A P parity
 WipeCore3548 A P A.zero x q b n T row W S parity∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row (num M 1) (sc M A.zero)) W∧
 (M).bit (headAtI M q b n T row (num M 3) h3) W∧
 (M).bit (headAtI M q b n T row (num M 4) h4) W∧
 RowCells3572 A P q b n T original row W (num M 1)∧
 RowCells3572 A P q b n T original row W (num M 3)∧
 RowCells3572 A P q b n T original row W (num M 4)∧
 MarkedEchoFrame3564 A P q b n T row W K K (if parity then 0 else 2)∧
 (∀p,ltP A (A.succ K) p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T row v p))
#print axioms rowOne3588
#print axioms rowTwo3588
#print axioms rowZero3588

include P in
theorem actualShortToWipe3588(K x r q b n T start e W F j m ip h3 h4 D:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(tab:BlockTables3580 A P q b e W j parity)(tail:TailTables3588 A P q b e W j D parity)
 (hq:ltP A (divState3540 A P j) q)(hqp:ltP A (roundState3564 A P j 3) q)(hr:ltP A r m)
 (hTime:leP A (sc M (A.add (sc M (A.add (blockRow3580 A start m K) r)) r)) T)
 (hX:leP A (A.succ x) T)(hM:leP A (A.succ m) T)(hK:leP A (A.succ K) T)
 (hip:leP A ip (sc M n))(hh3:leP A h3 T)(hh4:leP A h4 T)
 (hSource:∀p,ltP A p x→ oneBits3346 A P W (cellAtI M q b n T start (srcLane3540 A P parity) (A.succ p)))
 (hSrcL:twoBits3346 A P W (cellAtI M q b n T start (srcLane3540 A P parity) A.zero))
 (hSrcR:twoBits3346 A P W (cellAtI M q b n T start (srcLane3540 A P parity) (A.succ x)))
 (hSrcZ:∀p,ltP A (A.succ x) p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T start (srcLane3540 A P parity) p))
 (hBase:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T start (num M 1) (A.succ p)))
 (hLeft:twoBits3346 A P W (cellAtI M q b n T start (num M 1) A.zero))
 (hRight:twoBits3346 A P W (cellAtI M q b n T start (num M 1) (A.succ m)))
 (hCore:RemCore3588 A P K x r q b n T start W (divState3540 A P j) m ip h3 h4 parity):
 WipeReady3588 A P K x q b n T start (sc M (A.add (sc M (A.add (blockRow3580 A start m K) r)) r)) W (roundState3564 A P j 4) ip h3 h4 parity:=by
 let a:=A.add (blockRow3580 A start m K) r
 let t:=sc M a
 let p:=A.add t r
 let z:=sc M p
 change leP A z T at hTime
 change WipeReady3588 A P K x q b n T start z W (roundState3564 A P j 4) ip h3 h4 parity
 let u:=srcLane3540 A P parity
 let v:=dstLane3556 A P parity
 let S:=roundState3564 A P j 3
 have hsL:(if parity then 2 else 0)<5:=by cases parity <;> decide
 have hdL':(if parity then 0 else 2)<5:=by cases parity <;> decide
 have hu:num M (if parity then 2 else 0)=u:=rfl
 have hv:num M (if parity then 0 else 2)=v:=by cases parity <;> rfl
 have hpT:ltP A p T:=lt_le_trans A C _ _ _ (by rw [show z=A.succ p from scEq3005 A P p];exact lt_self_succ A C _) hTime
 have htT:leP A t T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hpT)
 have haT:ltP A a T:=lt_le_trans A C _ _ _ (by rw [show t=A.succ a from scEq3005 A P a];exact lt_self_succ A C _) htT
 have hrT:leP A (A.succ r) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hr)
   (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hM)
 obtain ⟨hst,hI,hsH,hbH,hdH,h3H,h4H,hKeepS,hKeepB,hKeep3,hKeep4,hdL,hdOne,hdZero⟩:=hCore
 have hSrcR':twoBits3346 A P W (cellAtI M q b n T a u (A.succ x)):=rowTwo3588 A P q b n T start a W u _ hX hKeepS hSrcR
 have hSrcPair:pairAtI M W (cellAtI M q b n T a u (A.succ x)) (num M 2):=Or.inr (Or.inr ⟨rfl,hSrcR'.1,hSrcR'.2⟩)
 have hBaseData:∀y,ltP A y m→ oneBits3346 A P W (cellAtI M q b n T a (num M 1) (A.succ y)):=by
   intro y hy
   exact rowOne3588 A P q b n T start a W _ _ (le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hy)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hM)) hKeepB (hBase y hy)
 have hBaseL:=rowTwo3588 A P q b n T start a W (num M 1) A.zero (zero_le A C _) hKeepB hLeft
 have hBaseR:=rowTwo3588 A P q b n T start a W (num M 1) (A.succ m) hM hKeepB hRight
 obtain ⟨hBackInit,hDestInit⟩:=actualShortBlockFrame3556 A P q b n T e W F a (divState3540 A P j) S r m K (A.succ x) parity hTrace tail.shortEnd hq haT hr hM hK hX hst hbH hBaseData hBaseL hBaseR hdH hdOne hdL hsH hSrcPair
 obtain ⟨_,_,hbKeep,_,_,hdKeep⟩:=actualBlockEnd3556 A P q b n T e W F a (divState3540 A P j) S r K (A.succ x) false parity hTrace tail.shortEnd hq haT hrT hK hX hst hbH ((onePair3540 A P _ _).mpr (hBaseData r hr)) hdH hsH (fun _=>hSrcPair)
 obtain ⟨hsH',hI',hsKeep⟩:=actualShortEchoStep3588 A P q b n T e W F a j (A.succ x) ip (A.succ x) (A.succ r) parity (if parity then 2 else 0) hsL hTrace tail.shortSrc haT hq hst hX hrT hsH hbH hSrcPair ((onePair3540 A P _ _).mpr (hBaseData r hr)) hX hip (hu.symm ▸ hsH) hI
 have hPhase:∃k∈[1],ltP A (roundState3564 A P j k) q∧(M).bit (stateAtI M q b n T a (roundState3564 A P j k)) W:=⟨1,by simp,hq,hst⟩
 obtain ⟨h3H',_,h3Keep⟩:=actualEchoStep3564 A P q b n T e W F a j h3 ip [1] 3 (by decide) hTrace tab.lane3a haT hPhase hh3 hip h3H hI
 obtain ⟨h4H',_,h4Keep⟩:=actualEchoStep3564 A P q b n T e W F a j h4 ip [1] 4 (by decide) hTrace tab.lane4a haT hPhase hh4 hip h4H hI
 have hBackRows:=allBaseBackRows3564 A P r q b n T t e W F S m hTrace tail.partialBack hqp (lt_le A _ _ hpT) (lt_le A _ _ hr) hM hBackInit
 have hStates:∀k,leP A k r→(M).bit (stateAtI M q b n T (A.add t k) S) W:=fun k hk=>(hBackRows k hk).1
 have hTime':leP A (A.add t (A.succ r)) T:=by rw [←shiftedSucc2989 A P];exact hTime
 have hSrcEcho:=actualBackDataEchoInterval3588 A P r q b n T t e W F j (A.succ x) ip m 3 (if parity then 2 else 0) hsL hTrace tail.partialSrc tail.partialBack hqp (lt_le A _ _ hpT) (lt_le A _ _ hr) hM hBackInit hX hip hsH' hI' r (le_refl A C _)
 have hsAll:RowCells3572 A P q b n T start p W u:=rowCellsTrans3572 A P q b n T start t p W u
   (rowCellsTrans3572 A P q b n T start a t W u hKeepS hsKeep) hSrcEcho.2.2
 obtain ⟨hpState,hpBase,_,hpMarker,_⟩:=baseBackAtLeft3548 A P r q b n T t W S m (hBackRows r (le_refl A C _))
 have hsOnes:∀y,ltP A y x→ oneBits3346 A P W (cellAtI M q b n T p u (A.succ y)):=by
   intro y hy
   exact rowOne3588 A P q b n T start p W u _ (le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hy)
      (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hX)) hsAll (hSource y hy)
 have hsLeft:=rowTwo3588 A P q b n T start p W u A.zero (zero_le A C _) hsAll hSrcL
 have hsTail:∀y,ltP A (A.succ x) y→leP A y T→zeroBits3548 A P W (cellAtI M q b n T p u y):=
   fun y hy ht=>rowZero3588 A P q b n T start p W u y ht hsAll (hSrcZ y hy ht)
 obtain ⟨hWipe,_,_,_⟩:=actualPartialExit3556 A P q b n T e W F p S (roundState3564 A P j 4) x parity hTrace tail.partialExit hqp hpT hX hpState hpBase hpMarker hSrcEcho.1 hsLeft hsOnes hsTail
 obtain ⟨_,hbHead,hbKeep2⟩:=actualFullBaseReturn3588 A P r q b n T t e W F S (roundState3564 A P j 4) m true parity hTrace tail.partialBack tail.partialExit hqp hTime' (lt_le A _ _ hr) hM hBackInit
 have hdeq:A.add t (A.succ r)=z:=(shiftedSucc2989 A P t r).symm
 have hdMarked:MarkedEchoFrame3564 A P q b n T t W K K (if parity then 0 else 2):=by
   obtain ⟨_,⟨y,hy,hh⟩,h1,h2,h3⟩:=hDestInit
   rw [(C).add0] at hy hh h1 h2 h3
   subst y
   unfold MarkedEchoFrame3564
   rw [hv]
   exact ⟨hh,h1,h2,h3⟩
 have hdt:leP A K T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hK
 have hdEcho:=echoWholePhase3564 A P r q b n T t e W F j K ip 3 (if parity then 0 else 2) hdL' hTrace tail.partialDst hqp hTime' hStates hdt hip hdMarked.1 hI'
 have h3Echo:=echoWholePhase3564 A P r q b n T t e W F j h3 ip 3 3 (by decide) hTrace tail.partial3 hqp hTime' hStates hh3 hip h3H' hI'
 have h4Echo:=echoWholePhase3564 A P r q b n T t e W F j h4 ip 3 4 (by decide) hTrace tail.partial4 hqp hTime' hStates hh4 hip h4H' hI'
 have hdMarked':=transportMarked3564 A P (A.succ r) q b n T t W K K ip (if parity then 0 else 2) hK hdEcho hdMarked
 have hbAll:RowCells3572 A P q b n T start z W (num M 1):=hdeq ▸ rowCellsTrans3572 A P q b n T start t (A.add t (A.succ r)) W _
   (rowCellsTrans3572 A P q b n T start a t W _ hKeepB hbKeep) hbKeep2
 have h3All:RowCells3572 A P q b n T start z W (num M 3):=hdeq ▸ rowCellsTrans3572 A P q b n T start t (A.add t (A.succ r)) W _
   (rowCellsTrans3572 A P q b n T start a t W _ hKeep3 h3Keep) h3Echo.2.2
 have h4All:RowCells3572 A P q b n T start z W (num M 4):=hdeq ▸ rowCellsTrans3572 A P q b n T start t (A.add t (A.succ r)) W _
   (rowCellsTrans3572 A P q b n T start a t W _ hKeep4 h4Keep) h4Echo.2.2
 refine ⟨hWipe,hdeq ▸ hdEcho.2.1,hdeq ▸ hbHead,hdeq ▸ h3Echo.1,hdeq ▸ h4Echo.1,hbAll,h3All,h4All,hdeq ▸ hdMarked',?_⟩
 intro y hy ht
 have hne:y≠A.succ K:=fun he=>lt_not_le A C _ _ hy (he ▸ le_refl A C _)
 have hky:ltP A K y:=lt_le_trans A C _ _ _ (lt_self_succ A C K) (lt_le A _ _ hy)
 obtain ⟨d0,d1⟩:=hdKeep y ht hne
 have hZero:zeroBits3548 A P W (cellAtI M q b n T t v y):=⟨fun hb=>(hdZero y ht hky).1 (d0.mpr hb),fun hb=>(hdZero y ht hky).2 (d1.mpr hb)⟩
 obtain ⟨e0,e1⟩:=hdEcho.2.2 y ht
 rw [hv,hdeq] at e0 e1
 exact ⟨fun hb=>hZero.1 (e0.mpr hb),fun hb=>hZero.2 (e1.mpr hb)⟩
#print axioms actualShortToWipe3588
end ATG.PAResearch.D3588
