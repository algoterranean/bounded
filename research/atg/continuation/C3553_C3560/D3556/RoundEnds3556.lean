import BackSweep3548
import WipeSweep3548
namespace ATG.PAResearch.D3556
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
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
theorem actualPartialExit3556(q b n T e W F i S D x:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:BackExitTable3548 A P q b e W S D true parity)
 (hq:ltP A S q)(hi:ltP A i T)(hx:leP A (A.succ x) T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hhB:(M).bit (headAtI M q b n T i (num M 1) A.zero) W)
 (hcB:twoBits3346 A P W (cellAtI M q b n T i (num M 1) A.zero))
 (hhS:(M).bit (headAtI M q b n T i (srcLane3540 A P parity) (A.succ x)) W)
 (hcS:twoBits3346 A P W (cellAtI M q b n T i (srcLane3540 A P parity) A.zero))
 (hOne:∀p,ltP A p x→ oneBits3346 A P W (cellAtI M q b n T i (srcLane3540 A P parity) (A.succ p)))
 (hTail:∀p,ltP A (A.succ x) p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T i (srcLane3540 A P parity) p)):
 WipeCore3548 A P A.zero x q b n T (sc M i) W D parity∧
 (M).bit (headAtI M q b n T (sc M i) (num M 1) (sc M A.zero)) W∧
 twoBits3346 A P W (cellAtI M q b n T (sc M i) (num M 1) A.zero)∧
 (∀p,leP A p T→p≠A.zero→
  ((M).bit (cellAtI M q b n T i (num M 1) p) W↔(M).bit (cellAtI M q b n T (sc M i) (num M 1) p) W)∧
  ((M).bit (sc M (cellAtI M q b n T i (num M 1) p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) (num M 1) p)) W)):=by
 obtain ⟨rid,hw,hst,hhB',hcB',hkeepB,hpartial⟩:=actualBaseExit3548 A P q b n T e W F i S D true parity hTrace hTable hq hi hs hhB hcB
 obtain ⟨hwr,hmv⟩:=hpartial rfl
 have hpre:A.succ x=sc M x:=(scEq3005 A P x).symm
 obtain ⟨_,hhS',hzero,hkeepS⟩:=overwriteLeft3338 A P q b n T i rid e W (srcLane3540 A P parity) (A.succ x) x A.zero
   (srcLaneLegal3540 A P parity) (hTrace.shape i (lt_le A _ _ hi)) hw hx hhS hpre hwr hmv
 refine ⟨?_,hhB',hcB',hkeepB⟩
 unfold WipeCore3548
 rw [(C).add0]
 refine ⟨hst,x,(C).add0 x,hhS',?_,?_,?_⟩
 · obtain ⟨h0,h1⟩:=hkeepS A.zero (zero_le A C _) (fun he=>(C).noZero x he.symm)
   exact ⟨h0.mp hcS.1,fun h=>hcS.2 (h1.mpr h)⟩
 · intro p hp
   have hp':leP A (A.succ p) x:=(succ_le_lt A C _ _).mpr hp
   have hxt:leP A x T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hx
   have hpt:leP A (A.succ p) T:=le_trans A C _ _ _ hp' hxt
   have hne:A.succ p≠A.succ x:=by
     intro he;exact lt_not_le A C _ _ (lt_self_succ A C x) (he ▸ hp')
   obtain ⟨h0,h1⟩:=hkeepS _ hpt hne
   exact ⟨fun h=>(hOne p hp).1 (h0.mpr h),h1.mp (hOne p hp).2⟩
 · intro p hp hpt
   by_cases he:p=A.succ x
   · rw [he];exact (zeroPair3548 A P _ _).mp hzero
   · have hpp:leP A (A.succ x) p:=(succ_le_lt A C _ _).mpr hp
     rcases (le_lt_or_eq A C _ _).mp hpp with ht|ht
     · obtain ⟨h0,h1⟩:=hkeepS _ hpt he
       exact ⟨fun h=>(hTail p ht hpt).1 (h0.mpr h),fun h=>(hTail p ht hpt).2 (h1.mpr h)⟩
     · exact False.elim (he ht.symm)
include P in
theorem wipeAtLeft3556(x q b n T start W S:A.α)(parity:Bool)
 (h:WipeCore3548 A P x x q b n T start W S parity):
 (M).bit (stateAtI M q b n T (A.add start x) S) W∧
 (M).bit (headAtI M q b n T (A.add start x) (srcLane3540 A P parity) A.zero) W∧
 twoBits3346 A P W (cellAtI M q b n T (A.add start x) (srcLane3540 A P parity) A.zero)∧
 ∀p,ltP A A.zero p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T (A.add start x) (srcLane3540 A P parity) p):=by
 obtain ⟨hs,p,he,hh,hm,_,hz⟩:=h
 have he':A.add x p=A.add x A.zero:=by rw [add_comm A C x p,he,(C).add0]
 have hzero:=add_cancel_left A C _ _ _ he'
 subst p
 exact ⟨hs,hh,hm,hz⟩
def WipeExitRow3556(q b e W S D:A.α)(parity:Bool)(a w0 w1 w2 w3 w4:A.α):Prop:=
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 let u:=srcLane3540 A P parity
 destRel3229 A P q b e W rid D∧
 pairAtI M e (actionAtI M q b rid u) A.zero∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) u)) (M).one
def WipeExitTable3556(q b e W S D:A.α)(parity:Bool):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→
 (if parity then w2 else w0)=num M 2→ WipeExitRow3556 A P q b e W S D parity a w0 w1 w2 w3 w4
include P in
theorem actualWipeExitSelected3556(q b n T e W F i S D:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:WipeExitTable3556 A P q b e W S D parity)
 (hq:ltP A S q)(hi:ltP A i T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hh:(M).bit (headAtI M q b n T i (srcLane3540 A P parity) A.zero) W)
 (hc:twoBits3346 A P W (cellAtI M q b n T i (srcLane3540 A P parity) A.zero)):
 ∃rid,workI M q b n T i rid e W∧
 pairAtI M e (actionAtI M q b rid (srcLane3540 A P parity)) A.zero∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (srcLane3540 A P parity))) (M).one∧
 (M).bit (stateAtI M q b n T (sc M i) D) W:=by
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 have hv:(if parity then w2 else w0)=num M 2:=by
   cases parity
   · exact readExact3548 A P q b n T i W (num M 0) A.zero w0 (num M 2) (numeralLt3532 A P 0 5 (by decide))
       hShape (zero_le A C _) hh (Or.inr (Or.inr ⟨rfl,hc.1,hc.2⟩)) hread.1
   · exact readExact3548 A P q b n T i W (num M 2) A.zero w2 (num M 2) (numeralLt3532 A P 2 5 (by decide))
       hShape (zero_le A C _) hh (Or.inr (Or.inr ⟨rfl,hc.1,hc.2⟩)) hread.2.2.1
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 obtain ⟨hDest,hwr,hmv⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4 hv
 obtain ⟨z,hz,hzBit,hRank⟩:=hnext
 have hActual:destRel3229 A P q b e W rid z:=⟨by rw [←scEq3005 A P];exact hz,
   fun k hk=>hRank k (lt_le A _ _ hk) ((strictPA3085 A P _ _).mpr hk)⟩
 have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
 have he:=codeDestCopies3237 A P q b e W W rid z D hTrace.static hTrace.static hr hActual hDest
 subst z
 exact ⟨rid,hwork,hwr,hmv,hzBit⟩
include P in
theorem actualWipeExit3556(q b n T e W F i S D:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:WipeExitTable3556 A P q b e W S D parity)
 (hq:ltP A S q)(hi:ltP A i T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hh:(M).bit (headAtI M q b n T i (srcLane3540 A P parity) A.zero) W)
 (hc:twoBits3346 A P W (cellAtI M q b n T i (srcLane3540 A P parity) A.zero))
 (hz:∀p,ltP A A.zero p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T i (srcLane3540 A P parity) p)):
 (M).bit (stateAtI M q b n T (sc M i) D) W∧
 (M).bit (headAtI M q b n T (sc M i) (srcLane3540 A P parity) A.zero) W∧
 ∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T (sc M i) (srcLane3540 A P parity) p):=by
 obtain ⟨rid,hw,hwr,hmv,hstate⟩:=actualWipeExitSelected3556 A P q b n T e W F i S D parity hTrace hTable hq hi hs hh hc
 obtain ⟨v,hv,hh',hm,hu⟩:=chosenWork3330 A P q b n T i rid e W (srcLane3540 A P parity) A.zero A.zero (M).one
   (srcLaneLegal3540 A P parity) (hTrace.shape i (lt_le A _ _ hi)) hw (zero_le A C _) hh hwr hmv
 have he:v=A.zero:=moveUnique3269 A P A.zero v A.zero (M).one hm (Or.inr (Or.inl ⟨rfl,rfl⟩))
 subst v
 refine ⟨hstate,hh',?_⟩
 intro p hp
 by_cases h:p=A.zero
 · exact (zeroPair3548 A P _ _).mp ((hu p hp).1 h)
 · have hl:ltP A A.zero p:=by
     rcases zero_or_succ A C p with he|⟨z,he⟩
     · exact False.elim (h he)
     · rw [he];exact succ_pos A C _
   obtain ⟨h0,h1⟩:=(hu p hp).2 h
   exact ⟨fun hb=>(hz p hl hp).1 (h0.mpr hb), fun hb=>(hz p hl hp).2 (h1.mpr hb)⟩
include P in
theorem actualFullWipe3556(x q b n T start e W F S D:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:WipeTable3548 A P q b e W S parity)(hExit:WipeExitTable3556 A P q b e W S D parity)
 (hq:ltP A S q)(hTime:ltP A (A.add start x) T)(hSize:leP A x T)
 (hInit:WipeCore3548 A P A.zero x q b n T start W S parity):
 (M).bit (stateAtI M q b n T (sc M (A.add start x)) D) W∧
 (M).bit (headAtI M q b n T (sc M (A.add start x)) (srcLane3540 A P parity) A.zero) W∧
 ∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T (sc M (A.add start x)) (srcLane3540 A P parity) p):=by
 have hh:=actualWipeSweep3548 A P x q b n T start e W F S parity hTrace hTable hq (lt_le A _ _ hTime) hSize hInit
 obtain ⟨hs,hhead,hcell,hzero⟩:=wipeAtLeft3556 A P x q b n T start W S parity hh
 exact actualWipeExit3556 A P q b n T e W F (A.add start x) S D parity hTrace hExit hq hTime hs hhead hcell hzero
#print axioms actualPartialExit3556
#print axioms wipeAtLeft3556
#print axioms actualWipeExitSelected3556
#print axioms actualWipeExit3556
#print axioms actualFullWipe3556
end ATG.PAResearch.D3556
