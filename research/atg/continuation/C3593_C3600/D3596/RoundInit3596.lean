import QuotientRound3588
import RoundBudget3535
namespace ATG.PAResearch.D3596
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572 ATG.PAResearch.D3580 ATG.PAResearch.D3588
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
theorem roundParityFlip3596(j:A.α)(parity:Bool)
 (h:∃z,j=A.add (A.mul (num M 2) z) (num M (if parity then 1 else 0))):
 ∃z,A.succ j=A.add (A.mul (num M 2) z) (num M (if !parity then 1 else 0)):=by
 obtain ⟨z,hz⟩:=h
 cases parity
 · refine ⟨z,?_⟩
   rw [hz]
   change A.succ (A.add (A.mul (num M 2) z) A.zero)=A.add (A.mul (num M 2) z) (num M 1)
   rw [(C).add0,show num M 1=A.succ A.zero from (numSucc2973 A P 0), (C).addS,(C).add0]
 · refine ⟨A.succ z,?_⟩
   rw [hz]
   change A.succ (A.add (A.mul (num M 2) z) (num M 1))=A.add (A.mul (num M 2) (A.succ z)) A.zero
   rw [(C).mulS,(C).add0,show num M 2=A.succ (num M 1) from numSucc2973 A P 1,(C).addS]
-- Exact elapsed length from before phase0 through quotient rewind.
include P in
theorem quotientCost3596(start m K r x:A.α)(h:DivRel A x m K r):
 quotientEndRow3588 A P (sc M start) m K r x=A.add start (roundCost3532 A P x K):=by
 unfold quotientEndRow3588 quotientWipeRow3588 blockRow3580 blockStride3580 roundCost3532
 simp only [scEq3005 A P,succ_add A C,(C).addS]
 rw [succ_mul A C,succ_mul A C,add_mul A C]
 letI : Std.Associative A.add := ⟨add_assoc A C⟩
 letI : Std.Commutative A.add := ⟨add_comm A C⟩
 have h3(y:A.α):A.mul (num M 3) y=A.add y (A.add y y):=by
   rw [show num M 3=A.succ (num M 2) from numSucc2973 A P 2,succ_mul A C,
      show num M 2=A.succ (num M 1) from numSucc2973 A P 1,succ_mul A C,show num M 1=oneA A from zero_add A C _,one_mul A C]
   ac_rfl
 have h5:num M 5=A.succ (A.succ (A.succ (A.succ (A.succ A.zero)))):=by
   rw [numSucc2973 A P 4,numSucc2973 A P 3,numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0]
   rfl
 rw [h3 x,h3 K,h5,h.1]
 simp only [succ_add A C,(C).addS,zero_add A C]
 ac_rfl
#print axioms roundParityFlip3596
#print axioms quotientCost3596
def RoundInitRow3596(q b e W S D:A.α)(parity:Bool)(a w0 w1 w2 w3 w4:A.α):Prop:=
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 let u:=dstLane3556 A P parity
 destRel3229 A P q b e W rid D∧
 pairAtI M e (actionAtI M q b rid u) (num M 2)∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) u)) (num M 2)
def RoundInitTable3596(q b e W S D:A.α)(parity:Bool):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→
 RoundInitRow3596 A P q b e W S D parity a w0 w1 w2 w3 w4
include P in
theorem actualRoundInitSelected3596(q b n T e W F i S D:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:RoundInitTable3596 A P q b e W S D parity)
 (hq:ltP A S q)(hi:ltP A i T)
 (hs:(M).bit (stateAtI M q b n T i S) W):
 ∃rid,workI M q b n T i rid e W∧
 pairAtI M e (actionAtI M q b rid (dstLane3556 A P parity)) (num M 2)∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (dstLane3556 A P parity))) (num M 2)∧
 (M).bit (stateAtI M q b n T (sc M i) D) W:=by
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 obtain ⟨hDest,hwr,hmv⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4
 obtain ⟨z,hz,hzBit,hRank⟩:=hnext
 have hActual:destRel3229 A P q b e W rid z:=⟨by rw [←scEq3005 A P];exact hz,
   fun k hk=>hRank k (lt_le A _ _ hk) ((strictPA3085 A P _ _).mpr hk)⟩
 have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
 have he:=codeDestCopies3237 A P q b e W W rid z D hTrace.static hTrace.static hr hActual hDest
 subst z
 exact ⟨rid,hwork,hwr,hmv,hzBit⟩

def RoundFrame3596(q b n T original row W S x ip h3 h4:A.α)(parity:Bool):Prop:=
 let u:=srcLane3540 A P parity
 let v:=dstLane3556 A P parity
 (M).bit (stateAtI M q b n T row S) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 MarkedEchoFrame3564 A P q b n T row W x (sc M A.zero) (if parity then 2 else 0)∧
 (∀p,ltP A (A.succ x) p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T row u p))∧
 (M).bit (headAtI M q b n T row v A.zero) W∧
 (∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T row v p))∧
 (M).bit (headAtI M q b n T row (num M 1) (sc M A.zero)) W∧
 (M).bit (headAtI M q b n T row (num M 3) h3) W∧
 (M).bit (headAtI M q b n T row (num M 4) h4) W∧
 RowCells3572 A P q b n T original row W (num M 1)∧
 RowCells3572 A P q b n T original row W (num M 3)∧
 RowCells3572 A P q b n T original row W (num M 4)
structure InitTables3596(q b e W j:A.α)(parity:Bool):Prop where
 dest : RoundInitTable3596 A P q b e W (roundState3564 A P j 0) (divState3540 A P j) parity
 src : EchoTable3564 A P q b e j [0] (if parity then 2 else 0)
 base : EchoTable3564 A P q b e j [0] 1
 lane3 : EchoTable3564 A P q b e j [0] 3
 lane4 : EchoTable3564 A P q b e j [0] 4
include P in
theorem actualRoundInit3596(q b n T original row e W F j x m ip h3 h4:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(tab:InitTables3596 A P q b e W j parity)
 (hq:ltP A (roundState3564 A P j 0) q)(hi:ltP A row T)
 (hip:leP A ip (sc M n))(hOne:leP A (sc M A.zero) T)(hh3:leP A h3 T)(hh4:leP A h4 T)
 (hFrame:RoundFrame3596 A P q b n T original row W (roundState3564 A P j 0) x ip h3 h4 parity):
 BlockCore3580 A P A.zero q b n T (sc M row) W (divState3540 A P j) m ip h3 h4 parity∧
 RowCells3572 A P q b n T row (sc M row) W (srcLane3540 A P parity)∧
 RowCells3572 A P q b n T original (sc M row) W (num M 1)∧
 RowCells3572 A P q b n T original (sc M row) W (num M 3)∧
 RowCells3572 A P q b n T original (sc M row) W (num M 4):=by
 obtain ⟨hst,hI,hSrc,_,hdH,hdZ,hbH,h3H,h4H,hKeepB,hKeep3,hKeep4⟩:=hFrame
 obtain ⟨rid,hw,hwr,hmv,hst'⟩:=actualRoundInitSelected3596 A P q b n T e W F row (roundState3564 A P j 0) (divState3540 A P j) parity hTrace tab.dest hq hi hst
 obtain ⟨_,hdH',hdWrite,hdKeep⟩:=overwriteRight3338 A P q b n T row rid e W (dstLane3556 A P parity) A.zero (num M 2)
    (dstLaneLegal3556 A P parity) (hTrace.shape row (lt_le A _ _ hi)) hw (zero_le A C _) hdH hwr hmv
 have hPhase:∃p∈[0],ltP A (roundState3564 A P j p) q∧(M).bit (stateAtI M q b n T row (roundState3564 A P j p)) W:=⟨0,by simp,hq,hst⟩
 have hu:(if parity then 2 else 0)<5:=by cases parity <;> decide
 obtain ⟨hsH',hI',hsKeep⟩:=actualEchoStep3564 A P q b n T e W F row j (sc M A.zero) ip [0] (if parity then 2 else 0) hu hTrace tab.src hi hPhase hOne hip hSrc.1 hI
 obtain ⟨hbH',_,hbKeep⟩:=actualEchoStep3564 A P q b n T e W F row j (sc M A.zero) ip [0] 1 (by decide) hTrace tab.base hi hPhase hOne hip hbH hI
 obtain ⟨h3H',_,h3Keep⟩:=actualEchoStep3564 A P q b n T e W F row j h3 ip [0] 3 (by decide) hTrace tab.lane3 hi hPhase hh3 hip h3H hI
 obtain ⟨h4H',_,h4Keep⟩:=actualEchoStep3564 A P q b n T e W F row j h4 ip [0] 4 (by decide) hTrace tab.lane4 hi hPhase hh4 hip h4H hI
 have hdL:twoBits3346 A P W (cellAtI M q b n T (sc M row) (dstLane3556 A P parity) A.zero):=by
   rcases hdWrite with ⟨he,_,_⟩|⟨he,_,_⟩|⟨_,h0,h1⟩
   · exact False.elim ((digitSeparation3269 A P).2.1 he.symm)
   · exact False.elim ((digitSeparation3269 A P).2.2 he.symm)
   · exact ⟨h0,h1⟩
 have hdZ':∀p,leP A p T→ltP A A.zero p→zeroBits3548 A P W (cellAtI M q b n T (sc M row) (dstLane3556 A P parity) p):=by
   intro p hp hlt
   have hne:p≠A.zero:=fun he=>lt_not_le A C _ _ (he ▸ hlt) (le_refl A C _)
   obtain ⟨h0,h1⟩:=hdKeep p hp hne
   exact ⟨fun hb=>(hdZ p hp).1 (h0.mpr hb),fun hb=>(hdZ p hp).2 (h1.mpr hb)⟩
 rw [scEq3005 A P A.zero] at hsH' hbH' hdH'
 exact ⟨blockInitial3580 A P q b n T (sc M row) W (divState3540 A P j) m ip h3 h4 parity hst' hI' hsH' hbH' hdH' h3H' h4H' hdL hdZ',
    hsKeep,rowCellsTrans3572 A P q b n T original row (sc M row) W _ hKeepB hbKeep,
    rowCellsTrans3572 A P q b n T original row (sc M row) W _ hKeep3 h3Keep,
    rowCellsTrans3572 A P q b n T original row (sc M row) W _ hKeep4 h4Keep⟩
#print axioms actualRoundInitSelected3596
#print axioms actualRoundInit3596
end ATG.PAResearch.D3596
