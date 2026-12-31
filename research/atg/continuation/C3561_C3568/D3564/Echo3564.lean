import ShortFrame3556
import MeasureSyntax3386
namespace ATG.PAResearch.D3564
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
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
def scanLane3564 {X:Type}(u:Nat)(w0 w1 w2 w3 w4:X):X:=
 match u with
 | 0=>w0
 | 1=>w1
 | 2=>w2
 | 3=>w3
 | _=>w4
noncomputable def roundState3564(j:A.α)(p:Nat):A.α:=globalCut3532 A P (roundOrd3532 A P j p)
-- Only actual static row bit identities: no dynamic tape or phase-run
-- conclusions are assumed. Phase roster is the finite actual controller.
def EchoRow3564(q b e j:A.α)(p u:Nat)(a w0 w1 w2 w3 w4:A.α):Prop:=
 let rid:=scanRowI M (roundState3564 A P j p) a w0 w1 w2 w3 w4
 pairAtI M e (actionAtI M q b rid (num M u)) (scanLane3564 u w0 w1 w2 w3 w4)∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (num M u))) (M).one∧
 pairAtI M e (actionAtI M q b rid (num M 5)) (M).one
def EchoTable3564(q b e j:A.α)(ps:List Nat)(u:Nat):Prop:=
 ∀p∈ps,∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→EchoRow3564 A P q b e j p u a w0 w1 w2 w3 w4
def FiniteEchoTable3564(q b e j:A.α)(ps:List Nat)(u:Nat):Prop:=
 ∀p∈ps,∀a w0 w1 w2 w3 w4:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→
 EchoRow3564 A P q b e j p u (num M a) (num M w0) (num M w1) (num M w2) (num M w3) (num M w4)
include P in
theorem finiteEchoTable3564(q b e j:A.α)(ps:List Nat)(u:Nat)(h:FiniteEchoTable3564 A P q b e j ps u):
 EchoTable3564 A P q b e j ps u:=by
 intro p hp a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4
 obtain ⟨a',ha',ea⟩:=finiteIndex2973 A P a 3 ha
 obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 h0
 obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 h1
 obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 h2
 obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 h3
 obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 h4
 rw [ea,e0,e1,e2,e3,e4]
 exact h p hp a' v0 v1 v2 v3 v4 ha' hv0 hv1 hv2 hv3 hv4
include P in
theorem readLane3564(q b n T i W w0 w1 w2 w3 w4:A.α)(u:Nat)(hu:u<5)
 (h0:readI M q b n T i (num M 0) w0 W)
 (h1:readI M q b n T i (num M 1) w1 W)
 (h2:readI M q b n T i (num M 2) w2 W)
 (h3:readI M q b n T i (num M 3) w3 W)
 (h4:readI M q b n T i (num M 4) w4 W):
 readI M q b n T i (num M u) (scanLane3564 u w0 w1 w2 w3 w4) W:=by
 interval_cases u <;> simp only [scanLane3564] <;> assumption
-- Generic selected lane stay: write actual scanned cell, move stay.
include P in
theorem actualEchoLane3564(q b n T i r e W j old val:A.α)
 (hj:ltP A j (num M 5))(hs:shapeI2997 M q b n T i W)(hw:workI M q b n T i r e W)
 (ho:leP A old T)(hh:(M).bit (headAtI M q b n T i j old) W)
 (hc:pairAtI M W (cellAtI M q b n T i j old) val)
 (hwr:pairAtI M e (actionAtI M q b r j) val)
 (hmv:pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) j)) (M).one):
 (M).bit (headAtI M q b n T (sc M i) j old) W∧
 ∀p,leP A p T→
 ((M).bit (cellAtI M q b n T i j p) W↔(M).bit (cellAtI M q b n T (sc M i) j p) W)∧
 ((M).bit (sc M (cellAtI M q b n T i j p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) j p)) W):=by
 obtain ⟨v,_,hv,hm,hu⟩:=chosenWork3330 A P q b n T i r e W j old val (M).one hj hs hw ho hh hwr hmv
 have he:v=old:=moveUnique3269 A P old v old (M).one hm (Or.inr (Or.inl ⟨rfl,rfl⟩))
 subst v
 refine ⟨hv,?_⟩
 intro p hp
 by_cases he:p=old
 · subst p
   exact pairBits3269 A P W W _ _ _ hc ((hu old hp).1 rfl)
 · exact (hu p hp).2 he
include P in
theorem actualEchoInput3564(q b n T i r h e W:A.α)
 (hw:nextInputI M q b n T i r h e W)
 (ha:pairAtI M e (actionAtI M q b r (num M 5)) (M).one):
 (M).bit (inputAtI M q b n T (sc M i) h) W:=by
 obtain ⟨a,_,ha',v,_,hv,hm⟩:=hw
 have he:=pairUnique3229 A P e _ _ _ ha' ha
 subst a
 have hEq:v=h:=inputMoveUnique3269 A P h v h (M).one (sc M n) hm (Or.inr (Or.inl ⟨rfl,rfl⟩))
 subst v
 exact hv

-- Physical one-step echo for real round selected state from an exact static row.
include P in
theorem actualEchoStep3564(q b n T e W F i j old ip:A.α)(ps:List Nat)(u:Nat)(hu:u<5)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:EchoTable3564 A P q b e j ps u)
 (hi:ltP A i T)
 (hPhase:∃p∈ps,ltP A (roundState3564 A P j p) q∧(M).bit (stateAtI M q b n T i (roundState3564 A P j p)) W)
 (ho:leP A old T)(hip:leP A ip (sc M n))
 (hh:(M).bit (headAtI M q b n T i (num M u) old) W)
 (hI:(M).bit (inputAtI M q b n T i ip) W):
 (M).bit (headAtI M q b n T (sc M i) (num M u) old) W∧
 (M).bit (inputAtI M q b n T (sc M i) ip) W∧
 ∀p,leP A p T→
 ((M).bit (cellAtI M q b n T i (num M u) p) W↔(M).bit (cellAtI M q b n T (sc M i) (num M u) p) W)∧
 ((M).bit (sc M (cellAtI M q b n T i (num M u) p)) W↔(M).bit (sc M (cellAtI M q b n T (sc M i) (num M u) p)) W):=by
 obtain ⟨p,hp,hq,hs⟩:=hPhase
 let S:=roundState3564 A P j p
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
 obtain ⟨hwr,hmv,him⟩:=hTable p hp a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4
 have hRead:=readLane3564 A P q b n T i W w0 w1 w2 w3 w4 u hu hread.1 hread.2.1 hread.2.2.1 hread.2.2.2.1 hread.2.2.2.2
 obtain ⟨r,hr,hrH,hrCell⟩:=hRead
 have hj:=numeralLt3532 A P u 5 hu
 obtain ⟨h0,_,_,hU⟩:=(hShape.2.2 (num M u) (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
 have he:r=old:=((hU r hr).mp hrH).trans ((hU old ho).mp hh).symm
 subst r
 obtain ⟨hhead,hkeep⟩:=actualEchoLane3564 A P q b n T i rid e W (num M u) old _ hj hShape hwork ho hh hrCell hwr hmv
 exact ⟨hhead,actualEchoInput3564 A P q b n T i rid ip e W hni him,hkeep⟩
#print axioms finiteEchoTable3564
#print axioms readLane3564
#print axioms actualEchoLane3564
#print axioms actualEchoInput3564
#print axioms actualEchoStep3564
-- Exact bit equivalence from actual arithmetic syntax, and arbitrary
-- represented interval preservation of the unaffected lane.
def bitIffD3564(W a b:PATerm):DFormula:=
 dand (.imp (bitD W a) (bitD W b)) (.imp (bitD W b) (bitD W a))
include P in
theorem bitIffExact3564(ρ:A.Env)(W a b:PATerm):
 feval E ρ (bitIffD3564 W a b)↔((M).bit (teval E ρ a) (teval E ρ W)↔(M).bit (teval E ρ b) (teval E ρ W)):=by
 unfold bitIffD3564
 rw [Arithmetic.dand_eval]
 change ((feval E ρ (bitD W a)→feval E ρ (bitD W b))∧
      (feval E ρ (bitD W b)→feval E ρ (bitD W a)))↔_
 simp only [bitD_internal E H Q]
 exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
include P in
theorem echoCellSuccExact3564(ρ:A.Env)(q b n T i j p:PATerm):
 teval E ρ (.add (anyCellT3540 q b n T i j p) (nTerm3101 1))=
 sc M (cellAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T)
   (teval E ρ i) (teval E ρ j) (teval E ρ p)):=by
 change A.add (teval E ρ (anyCellT3540 q b n T i j p)) (teval E ρ (nTerm3101 1))=_
 rw [anyCellExact3540 A P,nTermEval3101 A P,show num M 1=(M).one from zero_add A C _]
 rfl
-- Free k,l,q,b,n,T,start,W,old,ip. Bound p in cell equality.
def echoOldCell3564(u:Nat):PATerm:=anyCellT3540 (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (nTerm3101 u) (.var 0)
def echoNewCell3564(u:Nat):PATerm:=anyCellT3540 (.var 3) (.var 4) (.var 5) (.var 6) (.add (.var 7) (.var 1)) (nTerm3101 u) (.var 0)
def echoCellsD3564(u:Nat):DFormula:=.all (.imp (dle (.var 0) (.var 6))
 (dand (bitIffD3564 (.var 8) (echoOldCell3564 u) (echoNewCell3564 u))
  (bitIffD3564 (.var 8) (.add (echoOldCell3564 u) (nTerm3101 1)) (.add (echoNewCell3564 u) (nTerm3101 1)))))
def echoCoreD3564(u:Nat):DFormula:=dand
 (bitD (.var 7) (anyHeadT3540 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (nTerm3101 u) (.var 8)))
 (dand (bitD (.var 7) (inputT3386 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 9)))
   (echoCellsD3564 u))
def echoD3564(u:Nat):DFormula:=.imp (dle (.var 0) (.var 1)) (echoCoreD3564 u)
def echoEnv3564(l q b n T start W old ip:A.α):A.Env:=
 fun i=>if i=0 then l else if i=1 then q else if i=2 then b else if i=3 then n else if i=4 then T
 else if i=5 then start else if i=6 then W else if i=7 then old else ip
def EchoCore3564(k q b n T start W old ip:A.α)(u:Nat):Prop:=
 (M).bit (headAtI M q b n T (A.add start k) (num M u) old) W∧
 (M).bit (inputAtI M q b n T (A.add start k) ip) W∧
 ∀p,leP A p T→
 ((M).bit (cellAtI M q b n T start (num M u) p) W↔(M).bit (cellAtI M q b n T (A.add start k) (num M u) p) W)∧
 ((M).bit (sc M (cellAtI M q b n T start (num M u) p)) W↔(M).bit (sc M (cellAtI M q b n T (A.add start k) (num M u) p)) W)
include P in
theorem echoExact3564(k l q b n T start W old ip:A.α)(u:Nat):
 feval E (Arithmetic.push k (echoEnv3564 A l q b n T start W old ip)) (echoD3564 u)↔
 (leP A k l→EchoCore3564 A P k q b n T start W old ip u):=by
 unfold echoD3564
 change (feval E _ (dle _ _)→feval E _ (echoCoreD3564 u))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 unfold echoCoreD3564 EchoCore3564
 simp only [Arithmetic.dand_eval]
 rw [bitD_internal E H Q,anyHeadExact3540 A P,bitD_internal E H Q,inputTExact3386 A P,nTermEval3101 A P]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 unfold echoCellsD3564
 change (∀p,feval E _ (dle _ _)→feval E _ (dand _ _))↔_
 apply forall_congr'
 intro p
 rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,bitIffExact3564 A P,bitIffExact3564 A P]
 unfold echoOldCell3564 echoNewCell3564
 rw [echoCellSuccExact3564 A P,echoCellSuccExact3564 A P,anyCellExact3540 A P,anyCellExact3540 A P,nTermEval3101 A P]
 rfl
include P in
theorem echoAdvance3564(k l q b n T start e W F j old ip:A.α)(ps:List Nat)(u:Nat)(hu:u<5)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:EchoTable3564 A P q b e j ps u)
 (hk:ltP A k l)(hTime:leP A (A.add start l) T)
 (hPhase:∃p∈ps,ltP A (roundState3564 A P j p) q∧(M).bit (stateAtI M q b n T (A.add start k) (roundState3564 A P j p)) W)
 (ho:leP A old T)(hip:leP A ip (sc M n))
 (h:EchoCore3564 A P k q b n T start W old ip u):
 EchoCore3564 A P (A.succ k) q b n T start W old ip u:=by
 let row:=A.add start k
 have hi:ltP A row T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hk) hTime
 obtain ⟨hh,hI,hprev⟩:=h
 obtain ⟨hh',hI',hkeep⟩:=actualEchoStep3564 A P q b n T e W F row j old ip ps u hu hTrace hTable hi hPhase ho hip hh hI
 have hrow:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
 rw [hrow] at hh' hI' hkeep
 refine ⟨hh',hI',?_⟩
 intro p hp
 exact ⟨(hprev p hp).1.trans (hkeep p hp).1,(hprev p hp).2.trans (hkeep p hp).2⟩
include P in
theorem actualEchoInterval3564(l q b n T start e W F j old ip:A.α)(ps:List Nat)(u:Nat)(hu:u<5)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:EchoTable3564 A P q b e j ps u)
 (hTime:leP A (A.add start l) T)
 (hPhase:∀k,ltP A k l→∃p∈ps,ltP A (roundState3564 A P j p) q∧(M).bit (stateAtI M q b n T (A.add start k) (roundState3564 A P j p)) W)
 (ho:leP A old T)(hip:leP A ip (sc M n))
 (hh:(M).bit (headAtI M q b n T start (num M u) old) W)
 (hI:(M).bit (inputAtI M q b n T start ip) W):
 ∀k,leP A k l→EchoCore3564 A P k q b n T start W old ip u:=by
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
   exact echoAdvance3564 A P k l q b n T start e W F j old ip ps u hu hTrace hTable hlt hTime (hPhase k hlt) ho hip
     ((echoExact3564 A P _ _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 intro k hk
 exact (echoExact3564 A P _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C (echoD3564 u) ρ hb hs k) hk
include P in
theorem echoPair3564(k q b n T start W old ip:A.α)(u:Nat)(p v:A.α)(hp:leP A p T)
 (h:EchoCore3564 A P k q b n T start W old ip u):
 pairAtI M W (cellAtI M q b n T start (num M u) p) v↔pairAtI M W (cellAtI M q b n T (A.add start k) (num M u) p) v:=by
 obtain ⟨h0,h1⟩:=h.2.2 p hp
 unfold pairAtI
 rw [h0,h1]
#print axioms bitIffExact3564
#print axioms echoCellSuccExact3564
#print axioms echoExact3564
#print axioms echoAdvance3564
#print axioms actualEchoInterval3564
#print axioms echoPair3564
end ATG.PAResearch.D3564
