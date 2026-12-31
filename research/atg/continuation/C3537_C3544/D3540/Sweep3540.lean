import CutIndex3532
import RestorePhase3346
namespace ATG.PAResearch.D3540
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
noncomputable def srcLane3540(parity:Bool):A.α:=num M (if parity then 2 else 0)
noncomputable def divState3540(j:A.α):A.α:=globalCut3532 A P (roundOrd3532 A P j 1)
def DataRow3540(q b e W j:A.α)(parity:Bool)(a w0 w1 w2 w3 w4:A.α):Prop:=
 let S:=divState3540 A P j
 let r:=scanRowI M S a w0 w1 w2 w3 w4
 let u:=srcLane3540 A P parity
 destRel3229 A P q b e W r S ∧
 pairAtI M e (actionAtI M q b r u) (M).one ∧
 pairAtI M e (actionAtI M q b r (num M 1)) (M).one ∧
 pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) u)) (num M 2) ∧
 pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) (num M 1))) (num M 2)
def DataTable3540(q b e W j:A.α)(parity:Bool):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→
 (if parity then w2 else w0)=(M).one→w1=(M).one→DataRow3540 A P q b e W j parity a w0 w1 w2 w3 w4
def FiniteDataTable3540(q b e W j:A.α)(parity:Bool):Prop:=
 ∀a w0 w1 w2 w3 w4:Nat,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→w4≤2→
 (if parity then w2 else w0)=1→w1=1→
 DataRow3540 A P q b e W j parity (num M a) (num M w0) (num M w1) (num M w2) (num M w3) (num M w4)
include P in
theorem finiteDataTable3540(q b e W j:A.α)(parity:Bool)(h:FiniteDataTable3540 A P q b e W j parity):
 DataTable3540 A P q b e W j parity:=by
 intro a w0 w1 w2 w3 w4 ha h0 h1 h2 h3 h4 hv hs
 obtain ⟨a',ha',ea⟩:=finiteIndex2973 A P a 3 ha
 obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 h0
 obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 h1
 obtain ⟨v2,hv2,e2⟩:=finiteIndex2973 A P w2 2 h2
 obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 h3
 obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 h4
 have hs':v1=1:=numInj2981 A P (e1.symm.trans (hs.trans (zero_add A C _).symm))
 have hv':(if parity then v2 else v0)=1:=by
   cases parity
   · exact numInj2981 A P (e0.symm.trans (hv.trans (zero_add A C _).symm))
   · exact numInj2981 A P (e2.symm.trans (hv.trans (zero_add A C _).symm))
 rw [ea,e0,e1,e2,e3,e4]
 exact h a' v0 v1 v2 v3 v4 ha' hv0 hv1 hv2 hv3 hv4 hv' hs'
include P in
theorem srcLaneLegal3540(parity:Bool):ltP A (srcLane3540 A P parity) (num M 5):=by
 cases parity <;> exact numeralLt3532 A P _ _ (by decide)
include P in
theorem actualReadMatch3540(q b n T i W j old v:A.α)
 (hj:ltP A j (num M 5))(hs:shapeI2997 M q b n T i W)(ho:leP A old T)
 (hHead:(M).bit (headAtI M q b n T i j old) W)
 (hCell:pairAtI M W (cellAtI M q b n T i j old) (M).one)
 (hRead:∃p,leP A p T∧(M).bit (headAtI M q b n T i j p) W∧pairAtI M W (cellAtI M q b n T i j p) v):
 v=(M).one:=by
 obtain ⟨p,hp,hpH,hpc⟩:=hRead
 obtain ⟨r,_,_,hr⟩:=(hs.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
 have he:p=old:=((hr p hp).mp hpH).trans ((hr old ho).mp hHead).symm
 subst p
 exact pairUnique3229 A P W _ _ _ hpc hCell
include P in
theorem actualDataSelected3540(q b n T e W F i j oldS oldB:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:DataTable3540 A P q b e W j parity)
 (hq:ltP A (divState3540 A P j) q)(hi:ltP A i T)
 (hoS:leP A oldS T)(hoB:leP A oldB T)
 (hs:(M).bit (stateAtI M q b n T i (divState3540 A P j)) W)
 (hhS:(M).bit (headAtI M q b n T i (srcLane3540 A P parity) oldS) W)
 (hhB:(M).bit (headAtI M q b n T i (num M 1) oldB) W)
 (hcS:pairAtI M W (cellAtI M q b n T i (srcLane3540 A P parity) oldS) (M).one)
 (hcB:pairAtI M W (cellAtI M q b n T i (num M 1) oldB) (M).one):
 ∃rid,workI M q b n T i rid e W ∧
 pairAtI M e (actionAtI M q b rid (srcLane3540 A P parity)) (M).one ∧
 pairAtI M e (actionAtI M q b rid (num M 1)) (M).one ∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (srcLane3540 A P parity))) (num M 2) ∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (num M 1))) (num M 2) ∧
 (M).bit (stateAtI M q b n T (sc M i) (divState3540 A P j)) W:=by
 let S:=divState3540 A P j
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 have hvB:w1=(M).one:=actualReadMatch3540 A P q b n T i W (num M 1) oldB w1
   (numeralLt3532 A P 1 5 (by decide)) hShape hoB hhB hcB hread.2.1
 have hvS:(if parity then w2 else w0)=(M).one:=by
   cases parity
   · exact actualReadMatch3540 A P q b n T i W (num M 0) oldS w0
       (numeralLt3532 A P 0 5 (by decide)) hShape hoS hhS hcS hread.1
   · exact actualReadMatch3540 A P q b n T i W (num M 2) oldS w2
       (numeralLt3532 A P 2 5 (by decide)) hShape hoS hhS hcS hread.2.2.1
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 obtain ⟨hDest,hwS,hwB,hmS,hmB⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4 hvS hvB
 obtain ⟨z,hz,hzBit,hRank⟩:=hnext
 have hActual:destRel3229 A P q b e W rid z:=⟨by rw [←scEq3005 A P];exact hz,
   fun k hk=>hRank k (lt_le A _ _ hk) ((strictPA3085 A P _ _).mpr hk)⟩
 have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
 have he:=codeDestCopies3237 A P q b e W W rid z S hTrace.static hTrace.static hr hActual hDest
 subst z
 exact ⟨rid,hwork,hwS,hwB,hmS,hmB,hzBit⟩
open Arithmetic (feval teval)
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
def anyHeadT3540(q b n T i j p:PATerm):PATerm:=
 .add (baseT3346 q b n T i)
   (.add (headerT3346 q n) (.add (.mul j (.add T (nTerm3101 1))) p))
def anyCellT3540(q b n T i j p:PATerm):PATerm:=
 .add (baseT3346 q b n T i)
   (.add (cellsT3346 q n T) (.mul (nTerm3101 2) (.add (.mul j (.add T (nTerm3101 1))) p)))
include P in
theorem anyHeadExact3540(ρ:A.Env)(q b n T i j p:PATerm):
 teval E ρ (anyHeadT3540 q b n T i j p)=headAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n)
   (teval E ρ T) (teval E ρ i) (teval E ρ j) (teval E ρ p):=by
 simp only [anyHeadT3540,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
 unfold headAtI rowBaseI rowSizeI sc
 rw [show num M 1=(M).one from zero_add A C _]
 rfl
include P in
theorem anyCellExact3540(ρ:A.Env)(q b n T i j p:PATerm):
 teval E ρ (anyCellT3540 q b n T i j p)=cellAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n)
   (teval E ρ T) (teval E ρ i) (teval E ρ j) (teval E ρ p):=by
 simp only [anyCellT3540,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
 unfold cellAtI rowBaseI rowSizeI sc
 rw [show num M 1=(M).one from zero_add A C _]
 rfl
def sweepDataD3540(parity:Bool):DFormula:=.all (.imp (dlt (.var 0) (.var 2))
 (dand (oneBitsD3346 (.var 8) (anyCellT3540 (.var 3) (.var 4) (.var 5) (.var 6)
    (.add (.var 7) (.var 1)) (nTerm3101 (if parity then 2 else 0)) (.add (.var 10) (.var 0))))
  (oneBitsD3346 (.var 8) (anyCellT3540 (.var 3) (.var 4) (.var 5) (.var 6)
    (.add (.var 7) (.var 1)) (nTerm3101 1) (.add (.var 11) (.var 0))))))
def sweepCoreD3540(parity:Bool):DFormula:=dand
 (bitD (.var 7) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8)))
 (dand (bitD (.var 7) (anyHeadT3540 (.var 2) (.var 3) (.var 4) (.var 5)
      (.add (.var 6) (.var 0)) (nTerm3101 (if parity then 2 else 0)) (.add (.var 9) (.var 0))))
   (dand (bitD (.var 7) (anyHeadT3540 (.var 2) (.var 3) (.var 4) (.var 5)
       (.add (.var 6) (.var 0)) (nTerm3101 1) (.add (.var 10) (.var 0))))
     (sweepDataD3540 parity)))
def sweepD3540(parity:Bool):DFormula:=.imp (dle (.var 0) (.var 1)) (sweepCoreD3540 parity)
def sweepEnv3540(l q b n T start W S s0 b0:A.α):A.Env:=
 fun i=>if i=0 then l else if i=1 then q else if i=2 then b else if i=3 then n else if i=4 then T
   else if i=5 then start else if i=6 then W else if i=7 then S else if i=8 then s0 else b0
def SweepCore3540(k l q b n T start W S s0 b0:A.α)(parity:Bool):Prop:=
 (M).bit (stateAtI M q b n T (A.add start k) S) W∧
 (M).bit (headAtI M q b n T (A.add start k) (srcLane3540 A P parity) (A.add s0 k)) W∧
 (M).bit (headAtI M q b n T (A.add start k) (num M 1) (A.add b0 k)) W∧
 ∀p,ltP A p l→
   oneBits3346 A P W (cellAtI M q b n T (A.add start k) (srcLane3540 A P parity) (A.add s0 p))∧
   oneBits3346 A P W (cellAtI M q b n T (A.add start k) (num M 1) (A.add b0 p))
include P in
theorem sweepExact3540(k l q b n T start W S s0 b0:A.α)(parity:Bool):
 feval E (Arithmetic.push k (sweepEnv3540 A l q b n T start W S s0 b0)) (sweepD3540 parity)↔
 (leP A k l→SweepCore3540 A P k l q b n T start W S s0 b0 parity):=by
 unfold sweepD3540
 change (feval E _ (dle _ _)→feval E _ (sweepCoreD3540 parity))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 unfold sweepCoreD3540 SweepCore3540
 simp only [Arithmetic.dand_eval]
 rw [bitD_internal E H Q,stateTExact3346 A P,bitD_internal E H Q,anyHeadExact3540 A P,
     bitD_internal E H Q,anyHeadExact3540 A P,nTermEval3101 A P,nTermEval3101 A P]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 unfold sweepDataD3540
 change (∀p,feval E _ (dlt _ _)→feval E _ (dand _ _))↔_
 apply forall_congr'
 intro p
 rw [Arithmetic.dlt_eval E H,Arithmetic.dand_eval,oneBitsExact3346 A P,oneBitsExact3346 A P,
     anyCellExact3540 A P,anyCellExact3540 A P,nTermEval3101 A P,nTermEval3101 A P]
 rfl
include P in
theorem onePair3540(W p:A.α):pairAtI M W p (M).one↔oneBits3346 A P W p:=by
 constructor
 · intro hp
   rcases hp with ⟨he,_,_⟩|⟨_,h0,h1⟩|⟨he,_,_⟩
   · exact False.elim ((digitSeparation3269 A P).1 he.symm)
   · exact ⟨h0,h1⟩
   · exact False.elim ((digitSeparation3269 A P).2.2 he)
 · intro h
   exact Or.inr (Or.inl ⟨rfl,h.1,h.2⟩)
include P in
theorem sweepAdvance3540
 (k l q b n T start e W F j s0 b0:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:DataTable3540 A P q b e W j parity)
 (hq:ltP A (divState3540 A P j) q)(hk:ltP A k l)
 (hTime:leP A (A.add start l) T)(hS:leP A (A.add s0 l) T)(hB:leP A (A.add b0 l) T)
 (hCore:SweepCore3540 A P k l q b n T start W (divState3540 A P j) s0 b0 parity):
 SweepCore3540 A P (A.succ k) l q b n T start W (divState3540 A P j) s0 b0 parity:=by
 let row:=A.add start k
 have hi:ltP A row T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hk) hTime
 have hoS:leP A (A.add s0 k) T:=le_trans A C _ _ _ (add_mono_left A C _ _ s0 (lt_le A _ _ hk)) hS
 have hoB:leP A (A.add b0 k) T:=le_trans A C _ _ _ (add_mono_left A C _ _ b0 (lt_le A _ _ hk)) hB
 obtain ⟨hst,hhS,hhB,hcells⟩:=hCore
 have hpS:pairAtI M W (cellAtI M q b n T row (srcLane3540 A P parity) (A.add s0 k)) (M).one:=(onePair3540 A P _ _).mpr (hcells k hk).1
 have hpB:pairAtI M W (cellAtI M q b n T row (num M 1) (A.add b0 k)) (M).one:=(onePair3540 A P _ _).mpr (hcells k hk).2
 obtain ⟨rid,hw,hws,hwb,hms,hmb,hst'⟩:=actualDataSelected3540 A P q b n T e W F row j _ _ parity hTrace hTable hq hi hoS hoB hst hhS hhB hpS hpB
 have hshape:=hTrace.shape row (lt_le A _ _ hi)
 obtain ⟨_,hhS',hkeepS⟩:=divideLaneAdvance3532 A P q b n T row rid e W _ _ (srcLaneLegal3540 A P parity) hshape hw hoS hhS hpS hws hms
 obtain ⟨_,hhB',hkeepB⟩:=divideLaneAdvance3532 A P q b n T row rid e W _ _ (numeralLt3532 A P 1 5 (by decide)) hshape hw hoB hhB hpB hwb hmb
 have hrow:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
 rw [hrow] at hst' hhS' hhB' hkeepS hkeepB
 rw [shiftedSucc2989 A P s0 k] at hhS'
 rw [shiftedSucc2989 A P b0 k] at hhB'
 refine ⟨hst',hhS',hhB',?_⟩
 intro p hp
 have hsp:leP A (A.add s0 p) T:=le_trans A C _ _ _ (add_mono_left A C _ _ s0 (lt_le A _ _ hp)) hS
 have hbp:leP A (A.add b0 p) T:=le_trans A C _ _ _ (add_mono_left A C _ _ b0 (lt_le A _ _ hp)) hB
 exact ⟨(onePair3540 A P _ _).mp (hkeepS _ _ hsp ((onePair3540 A P _ _).mpr (hcells p hp).1)),
   (onePair3540 A P _ _).mp (hkeepB _ _ hbp ((onePair3540 A P _ _).mpr (hcells p hp).2))⟩
include P in
theorem actualDivideSweep3540
 (l q b n T start e W F j s0 b0:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:DataTable3540 A P q b e W j parity)
 (hq:ltP A (divState3540 A P j) q)
 (hTime:leP A (A.add start l) T)(hS:leP A (A.add s0 l) T)(hB:leP A (A.add b0 l) T)
 (hInit:SweepCore3540 A P A.zero l q b n T start W (divState3540 A P j) s0 b0 parity):
 SweepCore3540 A P l l q b n T start W (divState3540 A P j) s0 b0 parity:=by
 let ρ:=sweepEnv3540 A l q b n T start W (divState3540 A P j) s0 b0
 have hb:feval E (Arithmetic.push A.zero ρ) (sweepD3540 parity):=(sweepExact3540 A P _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hInit)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (sweepD3540 parity)):
   feval E (Arithmetic.push (A.succ k) ρ) (sweepD3540 parity):=by
   apply (sweepExact3540 A P _ _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k l:=(succ_le_lt A C _ _).mp hle
   exact sweepAdvance3540 A P k l q b n T start e W F j s0 b0 parity hTrace hTable hq hlt hTime hS hB
     ((sweepExact3540 A P _ _ _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 exact (sweepExact3540 A P _ _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C (sweepD3540 parity) ρ hb hs l) (le_refl A C _)
#print axioms anyHeadExact3540
#print axioms anyCellExact3540
#print axioms sweepExact3540
#print axioms onePair3540
#print axioms sweepAdvance3540
#print axioms actualDivideSweep3540
#print axioms finiteDataTable3540
#print axioms srcLaneLegal3540
#print axioms actualReadMatch3540
#print axioms actualDataSelected3540
end ATG.PAResearch.D3540
