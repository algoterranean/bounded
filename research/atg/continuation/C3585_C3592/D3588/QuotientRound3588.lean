import ShortToWipe3588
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
theorem actualDestMovingInterval3588(l q b n T start e W F S m:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hBack:DestBackTable3556 A P q b e W S parity)(hq:ltP A S q)
 (hTime:leP A (A.add start l) T)(hLM:leP A l m)(hSize:leP A (A.succ m) T)
 (hInit:DestBackCore3556 A P A.zero l q b n T start W S m parity):
 ∀k,leP A k l→MovingCells3572 A P k q b n T start W (if parity then 0 else 2):=by
 have hRows:=allDestBackRows3564 A P l q b n T start e W F S m parity hTrace hBack hq hTime hLM hSize hInit
 let ρ:=echoEnv3564 A l q b n T start W A.zero A.zero
 have hb:feval E (Arithmetic.push A.zero ρ) (movingD3572 (if parity then 0 else 2)):=by
   apply (movingExact3572 A P _ _ _ _ _ _ _ _ _).mpr
   intro _
   unfold MovingCells3572
   rw [(C).add0]
   exact fun _ _=>⟨Iff.rfl,Iff.rfl⟩
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (movingD3572 (if parity then 0 else 2))):
   feval E (Arithmetic.push (A.succ k) ρ) (movingD3572 (if parity then 0 else 2)):=by
   apply (movingExact3572 A P _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k l:=(succ_le_lt A C _ _).mp hle
   let row:=A.add start k
   have hi:ltP A row T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hTime
   obtain ⟨hst,⟨p,he,hh⟩,hData,hMarker,hRight⟩:=hRows k (lt_le A _ _ hlt)
   have hpl:leP A p l:=⟨k,he⟩
   have hmT:leP A m T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hSize
   have hp:leP A p T:=le_trans A C _ _ _ hpl (le_trans A C _ _ _ hLM hmT)
   have hpne:p≠A.zero:=by
     intro heq;rw [heq,zero_add A C] at he
     rw [he] at hlt
     exact lt_not_le A C _ _ hlt (le_refl A C _)
   obtain ⟨pre,hpre⟩:= (zero_or_succ A C p).resolve_left hpne
   have hprel:ltP A pre l:=(succ_le_lt A C _ _).mp (hpre ▸ hpl)
   have hprem:ltP A pre m:=lt_le_trans A C _ _ _ hprel hLM
   have hCell:pairAtI M W (cellAtI M q b n T row (dstLane3556 A P parity) p) (M).one:=by
     rw [hpre]
     exact (onePair3540 A P _ _).mpr (hData pre hprem)
   obtain ⟨rid,hw,hwr,hmv,hstate⟩:=actualDestBackSelected3556 A P q b n T e W F row S p parity hTrace hBack hq hi hp hst hh hCell
   have hkeep:=actualMovingCells3572 A P q b n T row rid e W (dstLane3556 A P parity) p (M).one A.zero
     (dstLaneLegal3556 A P parity) (hTrace.shape row (lt_le A _ _ hi)) hw hp hh hCell hwr hmv
   have hrow:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
   rw [hrow,dstLaneNum3556 A P parity] at hkeep
   have hprev:MovingCells3572 A P k q b n T start W (if parity then 0 else 2):=(movingExact3572 A P _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt)
   intro x hx
   exact ⟨(hprev x hx).1.trans (hkeep x hx).1,(hprev x hx).2.trans (hkeep x hx).2⟩
 intro k hk
 exact (movingExact3572 A P _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C (movingD3572 (if parity then 0 else 2)) ρ hb hs k) hk

include P in
theorem actualDestReturn3588(K q b n T start e W F S D:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hBack:DestBackTable3556 A P q b e W S parity)
 (hExit:DestExitTable3556 A P q b e W S D parity)(hq:ltP A S q)
 (hTime:ltP A (A.add start K) T)(hSize:leP A (A.succ K) T)
 (hInit:DestBackCore3556 A P A.zero K q b n T start W S K parity):
 let z:=sc M (A.add start K)
 (M).bit (stateAtI M q b n T z D) W∧
 (M).bit (headAtI M q b n T z (dstLane3556 A P parity) (sc M A.zero)) W∧
 RowCells3572 A P q b n T start z W (dstLane3556 A P parity):=by
 have hKeep:=actualDestMovingInterval3588 A P K q b n T start e W F S K parity hTrace hBack hq (lt_le A _ _ hTime) (le_refl A C _) hSize hInit K (le_refl A C _)
 have hEnd:=actualDestBack3556 A P K q b n T start e W F S K parity hTrace hBack hq (lt_le A _ _ hTime) (le_refl A C _) hSize hInit
 obtain ⟨hs,hh,_,hl,_⟩:=destBackAtLeft3556 A P K q b n T start W S K parity hEnd
 obtain ⟨hs',hh',hkeep⟩:=actualDestExit3556 A P q b n T e W F (A.add start K) S D parity hTrace hExit hq hTime hs hh hl
 exact ⟨hs',hh',rowCellsTrans3572 A P q b n T start (A.add start K) _ W _ (by cases parity <;> exact hKeep) hkeep⟩
#print axioms actualDestMovingInterval3588
#print axioms actualDestReturn3588

def RoundDone3588(K q b n T original row W D ip h3 h4:A.α)(parity:Bool):Prop:=
 let u:=srcLane3540 A P parity
 let v:=dstLane3556 A P parity
 (M).bit (stateAtI M q b n T row D) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row u A.zero) W∧
 (∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T row u p))∧
 (M).bit (headAtI M q b n T row (num M 1) (sc M A.zero)) W∧
 (M).bit (headAtI M q b n T row (num M 3) h3) W∧
 (M).bit (headAtI M q b n T row (num M 4) h4) W∧
 RowCells3572 A P q b n T original row W (num M 1)∧
 RowCells3572 A P q b n T original row W (num M 3)∧
 RowCells3572 A P q b n T original row W (num M 4)∧
 MarkedEchoFrame3564 A P q b n T row W K (sc M A.zero) (if parity then 0 else 2)∧
 (∀p,ltP A (A.succ K) p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T row v p))
include P in
theorem actualWipeDest3588(K x q b n T original row e W F j D ip h3 h4:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(tail:TailTables3588 A P q b e W j D parity)
 (hqW:ltP A (roundState3564 A P j 4) q)(hqD:ltP A (roundState3564 A P j 5) q)
 (hTime:leP A (sc M (A.add (sc M (A.add row x)) K)) T)
 (hX:leP A x T)(hK:leP A (A.succ K) T)
 (hip:leP A ip (sc M n))(hh3:leP A h3 T)(hh4:leP A h4 T)
 (hReady:WipeReady3588 A P K x q b n T original row W (roundState3564 A P j 4) ip h3 h4 parity):
 RoundDone3588 A P K q b n T original (sc M (A.add (sc M (A.add row x)) K)) W D ip h3 h4 parity:=by
 let t:=sc M (A.add row x)
 let z:=sc M (A.add t K)
 change leP A z T at hTime
 change RoundDone3588 A P K q b n T original z W D ip h3 h4 parity
 let u:=srcLane3540 A P parity
 let v:=dstLane3556 A P parity
 have hu:num M (if parity then 2 else 0)=u:=rfl
 have hv:num M (if parity then 0 else 2)=v:=by cases parity <;> rfl
 have hsL:(if parity then 2 else 0)<5:=by cases parity <;> decide
 have hdL:(if parity then 0 else 2)<5:=by cases parity <;> decide
 have hFinal:ltP A (A.add t K) T:=lt_le_trans A C _ _ _ (by rw [show z=A.succ (A.add t K) from scEq3005 A P _];exact lt_self_succ A C _) hTime
 have htT:leP A t T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hFinal)
 have hWTime:ltP A (A.add row x) T:=lt_le_trans A C _ _ _ (by rw [show t=A.succ (A.add row x) from scEq3005 A P _];exact lt_self_succ A C _) htT
 have hWTime':leP A (A.add row (A.succ x)) T:=by rw [←shiftedSucc2989 A P];exact htT
 have hdTime':leP A (A.add t (A.succ K)) T:=by rw [←shiftedSucc2989 A P];exact hTime
 have hOne:leP A (sc M A.zero) T:=by
   rw [scEq3005 A P]
   exact le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr (succ_pos A C K)) hK
 have hkt:leP A K T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hK
 obtain ⟨hWipe,hI,hbH,h3H,h4H,hKeepB,hKeep3,hKeep4,hdMarked,hdTail⟩:=hReady
 have hWRows:=allWipeRows3564 A P x q b n T row e W F (roundState3564 A P j 4) parity hTrace tail.wipe hqW (lt_le A _ _ hWTime) hX hWipe
 have hWStates:∀k,leP A k x→(M).bit (stateAtI M q b n T (A.add row k) (roundState3564 A P j 4)) W:=fun k hk=>(hWRows k hk).1
 obtain ⟨hst,hsH,hsBlank⟩:=actualFullWipe3556 A P x q b n T row e W F (roundState3564 A P j 4) (roundState3564 A P j 5) parity hTrace tail.wipe tail.wipeExit hqW hWTime hX hWipe
 have hEchoB:=echoWholePhase3564 A P x q b n T row e W F j (sc M A.zero) ip 4 1 (by decide) hTrace tail.wipeBase hqW hWTime' hWStates hOne hip hbH hI
 have hEchoD:=echoWholePhase3564 A P x q b n T row e W F j K ip 4 (if parity then 0 else 2) hdL hTrace tail.wipeDst hqW hWTime' hWStates hkt hip hdMarked.1 hI
 have hEcho3:=echoWholePhase3564 A P x q b n T row e W F j h3 ip 4 3 (by decide) hTrace tail.wipe3 hqW hWTime' hWStates hh3 hip h3H hI
 have hEcho4:=echoWholePhase3564 A P x q b n T row e W F j h4 ip 4 4 (by decide) hTrace tail.wipe4 hqW hWTime' hWStates hh4 hip h4H hI
 have he:A.add row (A.succ x)=t:=(shiftedSucc2989 A P row x).symm
 have he':A.add t (A.succ K)=z:=(shiftedSucc2989 A P t K).symm
 have hdMarked':MarkedEchoFrame3564 A P q b n T t W K K (if parity then 0 else 2):=
   he ▸ transportMarked3564 A P (A.succ x) q b n T row W K K ip (if parity then 0 else 2) hK hEchoD hdMarked
 have hdInit:DestBackCore3556 A P A.zero K q b n T t W (roundState3564 A P j 5) K parity:=by
   unfold DestBackCore3556
   rw [(C).add0]
   obtain ⟨hh,hd,hl,hr⟩:=hdMarked'
   rw [hv] at hh hd hl hr
   exact ⟨hst,⟨K,(C).add0 _,hh⟩,hd,hl,hr⟩
 have hDRows:=allDestBackRows3564 A P K q b n T t e W F (roundState3564 A P j 5) K parity hTrace tail.destBack hqD (lt_le A _ _ hFinal) (le_refl A C _) hK hdInit
 have hDStates:∀k,leP A k K→(M).bit (stateAtI M q b n T (A.add t k) (roundState3564 A P j 5)) W:=fun k hk=>(hDRows k hk).1
 obtain ⟨hst',hdH',hdKeep⟩:=actualDestReturn3588 A P K q b n T t e W F (roundState3564 A P j 5) D parity hTrace tail.destBack tail.destExit hqD hFinal hK hdInit
 have hB':=echoWholePhase3564 A P K q b n T t e W F j (sc M A.zero) ip 5 1 (by decide) hTrace tail.destBase hqD hdTime' hDStates hOne hip (he ▸ hEchoB.1) (he ▸ hEchoB.2.1)
 have hS':=echoWholePhase3564 A P K q b n T t e W F j A.zero ip 5 (if parity then 2 else 0) hsL hTrace tail.destSrc hqD hdTime' hDStates (zero_le A C _) hip (hu.symm ▸ hsH) (he ▸ hEchoB.2.1)
 have h3':=echoWholePhase3564 A P K q b n T t e W F j h3 ip 5 3 (by decide) hTrace tail.dest3 hqD hdTime' hDStates hh3 hip (he ▸ hEcho3.1) (he ▸ hEchoB.2.1)
 have h4':=echoWholePhase3564 A P K q b n T t e W F j h4 ip 5 4 (by decide) hTrace tail.dest4 hqD hdTime' hDStates hh4 hip (he ▸ hEcho4.1) (he ▸ hEchoB.2.1)
 have hBlank':∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T z u p):=by
   intro p hp
   have hCells:RowCells3572 A P q b n T t z W u:=he' ▸ (hu ▸ hS'.2.2)
   exact rowZero3588 A P q b n T t z W u p hp hCells (hsBlank p hp)
 have hBtotal:RowCells3572 A P q b n T original z W (num M 1):=rowCellsTrans3572 A P q b n T original t z W _
   (rowCellsTrans3572 A P q b n T original row t W _ hKeepB (he ▸ hEchoB.2.2)) (he' ▸ hB'.2.2)
 have h3total:RowCells3572 A P q b n T original z W (num M 3):=rowCellsTrans3572 A P q b n T original t z W _
   (rowCellsTrans3572 A P q b n T original row t W _ hKeep3 (he ▸ hEcho3.2.2)) (he' ▸ h3'.2.2)
 have h4total:RowCells3572 A P q b n T original z W (num M 4):=rowCellsTrans3572 A P q b n T original t z W _
   (rowCellsTrans3572 A P q b n T original row t W _ hKeep4 (he ▸ hEcho4.2.2)) (he' ▸ h4'.2.2)
 have hdAll:RowCells3572 A P q b n T row z W v:=rowCellsTrans3572 A P q b n T row t z W v
   (he ▸ (hv ▸ hEchoD.2.2)) hdKeep
 have hdFinal:MarkedEchoFrame3564 A P q b n T z W K (sc M A.zero) (if parity then 0 else 2):=by
   unfold MarkedEchoFrame3564 at hdMarked ⊢
   rw [hv] at hdMarked ⊢
   refine ⟨hdH',?_,?_,?_⟩
   · intro p hp
     exact rowOne3588 A P q b n T row z W v _ (le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp) hkt) hdAll (hdMarked.2.1 p hp)
   · exact rowTwo3588 A P q b n T row z W v A.zero (zero_le A C _) hdAll hdMarked.2.2.1
   · exact rowTwo3588 A P q b n T row z W v _ hK hdAll hdMarked.2.2.2
 have hsHead:(M).bit (headAtI M q b n T z u A.zero) W:=by rw [←he',←hu];exact hS'.1
 exact ⟨hst',he' ▸ hB'.2.1,hsHead,hBlank',he' ▸ hB'.1,he' ▸ h3'.1,he' ▸ h4'.1,hBtotal,h3total,h4total,hdFinal,
   fun p hp ht=>rowZero3588 A P q b n T row z W v p ht hdAll (hdTail p hp ht)⟩
#print axioms actualWipeDest3588

noncomputable def quotientWipeRow3588(start m K r:A.α):A.α:=
 sc M (A.add (sc M (A.add (blockRow3580 A start m K) r)) r)
noncomputable def quotientEndRow3588(start m K r x:A.α):A.α:=
 sc M (A.add (sc M (A.add (quotientWipeRow3588 A P start m K r) x)) K)
-- Entire native quotient round from its divide-entry row. The round-init
-- marker row precedes this theorem; the exact output row is a native D.
include P in
theorem actualQuotientRound3588(K x r q b n T start e W F j m ip h3 h4 D:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(tab:BlockTables3580 A P q b e W j parity)(tail:TailTables3588 A P q b e W j D parity)
 (hq:ltP A (divState3540 A P j) q)(hqB:ltP A (roundState3564 A P j 2) q)
 (hqp:ltP A (roundState3564 A P j 3) q)(hqw:ltP A (roundState3564 A P j 4) q)(hqd:ltP A (roundState3564 A P j 5) q)
 (hDiv:DivRel A x m K r)(hTime:leP A (quotientEndRow3588 A P start m K r x) T)
 (hX:leP A (A.succ x) T)(hM:leP A (A.succ m) T)(hK:leP A (A.succ K) T)
 (hip:leP A ip (sc M n))(hh3:leP A h3 T)(hh4:leP A h4 T)
 (hSource:∀p,ltP A p x→ oneBits3346 A P W (cellAtI M q b n T start (srcLane3540 A P parity) (A.succ p)))
 (hSrcL:twoBits3346 A P W (cellAtI M q b n T start (srcLane3540 A P parity) A.zero))
 (hSrcR:twoBits3346 A P W (cellAtI M q b n T start (srcLane3540 A P parity) (A.succ x)))
 (hSrcZ:∀p,ltP A (A.succ x) p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T start (srcLane3540 A P parity) p))
 (hBase:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T start (num M 1) (A.succ p)))
 (hLeft:twoBits3346 A P W (cellAtI M q b n T start (num M 1) A.zero))
 (hRight:twoBits3346 A P W (cellAtI M q b n T start (num M 1) (A.succ m)))
 (hInit:BlockCore3580 A P A.zero q b n T start W (divState3540 A P j) m ip h3 h4 parity):
 RoundDone3588 A P K q b n T start (quotientEndRow3588 A P start m K r x) W D ip h3 h4 parity:=by
 let a:=blockRow3580 A start m K
 let b0:=A.add a r
 let w:=quotientWipeRow3588 A P start m K r
 let z:=quotientEndRow3588 A P start m K r x
 have grow(t y:A.α):leP A t (sc M (A.add t y)):=by
   rw [scEq3005 A P]
   exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
 have hwz:leP A w z:=le_trans A C _ _ _ (grow w x) (grow (sc M (A.add w x)) K)
 have hbw:leP A b0 w:=le_trans A C _ _ _
    (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) (grow (sc M b0) r)
 have hwT:leP A w T:=le_trans A C _ _ _ hwz hTime
 have hbT:leP A b0 T:=le_trans A C _ _ _ hbw hwT
 have haT:leP A a T:=le_trans A C _ _ _ (add_ge_left A _ _) hbT
 have hBlock:=actualRepeatedBlocks3580 A P K x q b n T start e W F j m ip h3 h4 parity hTrace tab hq hqB (div_bound A C x m K r hDiv).1 haT hX hM hK hip hh3 hh4 hSource hBase hLeft hRight hInit K (le_refl A C _)
 have hRem:=actualRemainder3588 A P K x r q b n T start e W F j m ip h3 h4 parity hTrace tab hq hDiv hbT hX hM hK hip hh3 hh4 hSource hBase hBlock
 have hWipe:=actualShortToWipe3588 A P K x r q b n T start e W F j m ip h3 h4 D parity hTrace tab tail hq hqp hDiv.2 hwT hX hM hK hip hh3 hh4 hSource hSrcL hSrcR hSrcZ hBase hLeft hRight hRem
 exact actualWipeDest3588 A P K x q b n T start w e W F j D ip h3 h4 parity hTrace tail hqw hqd hTime
   (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hX) hK hip hh3 hh4 hWipe
#print axioms actualQuotientRound3588
end ATG.PAResearch.D3588
