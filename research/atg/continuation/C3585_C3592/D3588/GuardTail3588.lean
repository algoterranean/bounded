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

def BaseDataEchoTable3588(q b e j:A.α)(phase u:Nat):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→w1=(M).one→EchoRow3564 A P q b e j phase u a w0 w1 w2 w3 w4
def FiniteBaseDataEchoTable3588(q b e j:A.α)(phase u:Nat):Prop:=
 ∀a w0 w1 w2 w3 w4:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→w1=1→
 EchoRow3564 A P q b e j phase u (num M a) (num M w0) (num M w1) (num M w2) (num M w3) (num M w4)
include P in
theorem finiteBaseDataEchoTable3588(q b e j:A.α)(phase u:Nat)(h:FiniteBaseDataEchoTable3588 A P q b e j phase u):
 BaseDataEchoTable3588 A P q b e j phase u:=by
 intro a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4 hs
 obtain ⟨a',ha',ea⟩:=finiteIndex2973 A P a 3 ha
 obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 h0
 obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 h1
 obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 h2
 obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 h3
 obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 h4
 have hs':v1=1:=numInj2981 A P (e1.symm.trans (hs.trans (zero_add A C _).symm))
 rw [ea,e0,e1,e2,e3,e4]
 exact h a' v0 v1 v2 v3 v4 ha' hv0 hv1 hv2 hv3 hv4 hs'
include P in
theorem actualBaseDataEchoStep3588(q b n T e W F i j old ip:A.α)(oldB:A.α)(phase u:Nat)(hu:u<5)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:BaseDataEchoTable3588 A P q b e j phase u)
 (hi:ltP A i T)
 (hq:ltP A (roundState3564 A P j phase) q)
 (hs:(M).bit (stateAtI M q b n T i (roundState3564 A P j phase)) W)
 (hoB:leP A oldB T)
 (hhB:(M).bit (headAtI M q b n T i (num M 1) oldB) W)
 (hcB:pairAtI M W (cellAtI M q b n T i (num M 1) oldB) (M).one)
 (ho:leP A old T)(hip:leP A ip (sc M n))
 (hh:(M).bit (headAtI M q b n T i (num M u) old) W)
 (hI:(M).bit (inputAtI M q b n T i ip) W):
 (M).bit (headAtI M q b n T (sc M i) (num M u) old) W∧
 (M).bit (inputAtI M q b n T (sc M i) ip) W∧
 ∀p,leP A p T→
 ((M).bit (cellAtI M q b n T i (num M u) p) W↔(M).bit (cellAtI M q b n T (sc M i) (num M u) p) W)∧
 ((M).bit (sc M (cellAtI M q b n T i (num M u) p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) (num M u) p)) W):=by
 let S:=roundState3564 A P j phase
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip',hip',hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 obtain ⟨ip0,_,hIpU⟩:=hShape.2.1
 have heIp:ip'=ip:=((hIpU ip' hip').mp hib).trans ((hIpU ip hip).mp hI).symm
 subst ip'
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 have hvB:w1=(M).one:=readExact3548 A P q b n T i W (num M 1) oldB w1 (M).one
   (numeralLt3532 A P 1 5 (by decide)) hShape hoB hhB hcB hread.2.1
 obtain ⟨hwr,hmv,him⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4 hvB
 have hRead:=readLane3564 A P q b n T i W w0 w1 w2 w3 w4 u hu hread.1 hread.2.1 hread.2.2.1 hread.2.2.2.1 hread.2.2.2.2
 obtain ⟨r,hr,hrH,hrCell⟩:=hRead
 have hj:=numeralLt3532 A P u 5 hu
 obtain ⟨h0,_,_,hU⟩:=(hShape.2.2 (num M u) (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
 have he:r=old:=((hU r hr).mp hrH).trans ((hU old ho).mp hh).symm
 subst r
 obtain ⟨hhead,hkeep⟩:=actualEchoLane3564 A P q b n T i rid e W (num M u) old _ hj hShape hwork ho hh hrCell hwr hmv
 exact ⟨hhead,actualEchoInput3564 A P q b n T i rid ip e W hni him,hkeep⟩
def ShortEchoTable3588(q b e j:A.α)(parity:Bool)(u:Nat):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→(if parity then w2 else w0)=num M 2→w1=(M).one→EchoRow3564 A P q b e j 1 u a w0 w1 w2 w3 w4
def FiniteShortEchoTable3588(q b e j:A.α)(parity:Bool)(u:Nat):Prop:=
 ∀a w0 w1 w2 w3 w4:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→(if parity then w2 else w0)=2→w1=1→
 EchoRow3564 A P q b e j 1 u (num M a) (num M w0) (num M w1) (num M w2) (num M w3) (num M w4)
include P in
theorem finiteShortEchoTable3588(q b e j:A.α)(parity:Bool)(u:Nat)(h:FiniteShortEchoTable3588 A P q b e j parity u):
 ShortEchoTable3588 A P q b e j parity u:=by
 intro a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4 hv hs
 obtain ⟨a',ha',ea⟩:=finiteIndex2973 A P a 3 ha
 obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 h0
 obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 h1
 obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 h2
 obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 h3
 obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 h4
 have hs':v1=1:=numInj2981 A P (e1.symm.trans (hs.trans (zero_add A C _).symm))
 have hv':(if parity then v2 else v0)=2:=by
   cases parity
   · exact numInj2981 A P (e0.symm.trans hv)
   · exact numInj2981 A P (e2.symm.trans hv)
 rw [ea,e0,e1,e2,e3,e4]
 exact h a' v0 v1 v2 v3 v4 ha' hv0 hv1 hv2 hv3 hv4 hv' hs'
include P in
theorem actualShortEchoStep3588(q b n T e W F i j old ip:A.α)(oldS oldB:A.α)(parity:Bool)(u:Nat)(hu:u<5)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:ShortEchoTable3588 A P q b e j parity u)
 (hi:ltP A i T)
 (hq:ltP A (divState3540 A P j) q)
 (hs:(M).bit (stateAtI M q b n T i (divState3540 A P j)) W)
 (hoS:leP A oldS T)(hoB:leP A oldB T)
 (hhS:(M).bit (headAtI M q b n T i (srcLane3540 A P parity) oldS) W)
 (hhB:(M).bit (headAtI M q b n T i (num M 1) oldB) W)
 (hcS:pairAtI M W (cellAtI M q b n T i (srcLane3540 A P parity) oldS) (num M 2))
 (hcB:pairAtI M W (cellAtI M q b n T i (num M 1) oldB) (M).one)
 (ho:leP A old T)(hip:leP A ip (sc M n))
 (hh:(M).bit (headAtI M q b n T i (num M u) old) W)
 (hI:(M).bit (inputAtI M q b n T i ip) W):
 (M).bit (headAtI M q b n T (sc M i) (num M u) old) W∧
 (M).bit (inputAtI M q b n T (sc M i) ip) W∧
 ∀p,leP A p T→
 ((M).bit (cellAtI M q b n T i (num M u) p) W↔(M).bit (cellAtI M q b n T (sc M i) (num M u) p) W)∧
 ((M).bit (sc M (cellAtI M q b n T i (num M u) p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) (num M u) p)) W):=by
 let S:=divState3540 A P j
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip',hip',hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 obtain ⟨ip0,_,hIpU⟩:=hShape.2.1
 have heIp:ip'=ip:=((hIpU ip' hip').mp hib).trans ((hIpU ip hip).mp hI).symm
 subst ip'
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 have hvB:w1=(M).one:=actualReadMatch3540 A P q b n T i W (num M 1) oldB w1
   (numeralLt3532 A P 1 5 (by decide)) hShape hoB hhB hcB hread.2.1
 have hvS:(if parity then w2 else w0)=num M 2:=by
   cases parity
   · exact readExact3548 A P q b n T i W (num M 0) oldS w0 (num M 2)
       (numeralLt3532 A P 0 5 (by decide)) hShape hoS hhS hcS hread.1
   · exact readExact3548 A P q b n T i W (num M 2) oldS w2 (num M 2)
       (numeralLt3532 A P 2 5 (by decide)) hShape hoS hhS hcS hread.2.2.1
 obtain ⟨hwr,hmv,him⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4 hvS hvB
 have hRead:=readLane3564 A P q b n T i W w0 w1 w2 w3 w4 u hu hread.1 hread.2.1 hread.2.2.1 hread.2.2.2.1 hread.2.2.2.2
 obtain ⟨r,hr,hrH,hrCell⟩:=hRead
 have hj:=numeralLt3532 A P u 5 hu
 obtain ⟨h0,_,_,hU⟩:=(hShape.2.2 (num M u) (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
 have he:r=old:=((hU r hr).mp hrH).trans ((hU old ho).mp hh).symm
 subst r
 obtain ⟨hhead,hkeep⟩:=actualEchoLane3564 A P q b n T i rid e W (num M u) old _ hj hShape hwork ho hh hrCell hwr hmv
 exact ⟨hhead,actualEchoInput3564 A P q b n T i rid ip e W hni him,hkeep⟩
include P in
theorem actualBackDataEchoInterval3588(l q b n T start e W F j old ip:A.α)(m:A.α)(phase u:Nat)(hu:u<5)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:BaseDataEchoTable3588 A P q b e j phase u)
 (hBack:BackTable3548 A P q b e W (roundState3564 A P j phase))(hq:ltP A (roundState3564 A P j phase) q)
 (hTime:leP A (A.add start l) T)
 (hLM:leP A l m)(hSize:leP A (A.succ m) T)
 (hInit:BackCore3548 A P A.zero l q b n T start W (roundState3564 A P j phase) m)
 (ho:leP A old T)(hip:leP A ip (sc M n))
 (hh:(M).bit (headAtI M q b n T start (num M u) old) W)
 (hI:(M).bit (inputAtI M q b n T start ip) W):
 ∀k,leP A k l→EchoCore3564 A P k q b n T start W old ip u:=by
 have hRows:=allBaseBackRows3564 A P l q b n T start e W F (roundState3564 A P j phase) m hTrace hBack hq hTime hLM hSize hInit
 let ρ:=echoEnv3564 A l q b n T start W old ip
 have hb:feval E (Arithmetic.push A.zero ρ) (echoD3564 u):=by
   apply (echoExact3564 A P _ _ _ _ _ _ _ _ _ _ _).mpr
   intro _
   unfold EchoCore3564
   rw [(C).add0]
   exact ⟨hh,hI,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (echoD3564 u)):
   feval E (Arithmetic.push (A.succ k) ρ) (echoD3564 u):=by
   apply (echoExact3564 A P _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k l:=(succ_le_lt A C _ _).mp hle
   let row:=A.add start k
   have hi:ltP A row T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hTime
   obtain ⟨hst,⟨p,he,hhB⟩,hData,hMarker,hRight⟩:=hRows k (lt_le A _ _ hlt)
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
   have hCell:pairAtI M W (cellAtI M q b n T row (num M 1) p) (M).one:=by
     rw [hpre]
     exact (onePair3540 A P _ _).mpr (hData pre hprem)
   obtain ⟨hh,hI,hprev⟩:=(echoExact3564 A P _ _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt)
   obtain ⟨hh',hI',hk'⟩:=actualBaseDataEchoStep3588 A P q b n T e W F row j old ip p phase u hu hTrace hTable hi hq hst hp hhB hCell ho hip hh hI
   have hrow:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
   rw [hrow] at hh' hI' hk'
   exact ⟨hh',hI',fun p hp=>⟨(hprev p hp).1.trans (hk' p hp).1,(hprev p hp).2.trans (hk' p hp).2⟩⟩
 intro k hk
 exact (echoExact3564 A P _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C (echoD3564 u) ρ hb hs k) hk
include P in
theorem actualFullBaseReturn3588(l q b n T start e W F S D m:A.α)(isPartial parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hBack:BackTable3548 A P q b e W S)
 (hExit:BackExitTable3548 A P q b e W S D isPartial parity)
 (hq:ltP A S q)(hTime:leP A (A.add start (A.succ l)) T)(hLM:leP A l m)(hSize:leP A (A.succ m) T)
 (hInit:BackCore3548 A P A.zero l q b n T start W S m):
 (M).bit (stateAtI M q b n T (A.add start (A.succ l)) D) W∧
 (M).bit (headAtI M q b n T (A.add start (A.succ l)) (num M 1) (sc M A.zero)) W∧
 MovingCells3572 A P (A.succ l) q b n T start W 1:=by
 let row:=A.add start l
 have hi:ltP A row T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start (lt_self_succ A C l)) hTime
 have hTime':leP A row T:=lt_le A _ _ hi
 have hKeep:=actualBackMovingInterval3572 A P l q b n T start e W F S m hTrace hBack hq hTime' hLM hSize hInit l (le_refl A C _)
 have hEnd:=actualBaseBack3548 A P l q b n T start e W F S m hTrace hBack hq hTime' hLM hSize hInit
 obtain ⟨hs,hh,hd,hl,hr⟩:=baseBackAtLeft3548 A P l q b n T start W S m hEnd
 obtain ⟨_,_,hs',hh',hl',hkeep,_⟩:=actualBaseExit3548 A P q b n T e W F row S D isPartial parity hTrace hExit hq hi hs hh hl
 have he:sc M row=A.add start (A.succ l):=shiftedSucc2989 A P start l
 rw [he] at hs' hh' hl' hkeep
 refine ⟨hs',hh',?_⟩
 intro p hp
 have hlast:((M).bit (cellAtI M q b n T row (num M 1) p) W↔(M).bit (cellAtI M q b n T (A.add start (A.succ l)) (num M 1) p) W)∧
    ((M).bit (sc M (cellAtI M q b n T row (num M 1) p)) W↔(M).bit (sc M (cellAtI M q b n T (A.add start (A.succ l)) (num M 1) p)) W):=by
   by_cases h:p=A.zero
   · subst p
     exact ⟨⟨fun _=>hl'.1,fun _=>hl.1⟩,⟨fun a=>False.elim (hl.2 a),fun a=>False.elim (hl'.2 a)⟩⟩
   · exact hkeep p hp h
 exact ⟨(hKeep p hp).1.trans hlast.1,(hKeep p hp).2.trans hlast.2⟩
#print axioms finiteBaseDataEchoTable3588
#print axioms actualBaseDataEchoStep3588
#print axioms finiteShortEchoTable3588
#print axioms actualShortEchoStep3588
#print axioms actualBackDataEchoInterval3588
#print axioms actualFullBaseReturn3588
end ATG.PAResearch.D3588
