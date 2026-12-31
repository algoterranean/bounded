import Sweep3540
namespace ATG.PAResearch.D3548
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338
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
def WipeRow3548(q b e W S:A.α)(parity:Bool)(a w0 w1 w2 w3 w4:A.α):Prop:=
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 let u:=srcLane3540 A P parity
 destRel3229 A P q b e W rid S∧
 pairAtI M e (actionAtI M q b rid u) A.zero∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) u)) A.zero
def WipeTable3548(q b e W S:A.α)(parity:Bool):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→
 (if parity then w2 else w0)=(M).one→ WipeRow3548 A P q b e W S parity a w0 w1 w2 w3 w4
include P in
theorem actualWipeSelected3548(q b n T e W F i S old:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:WipeTable3548 A P q b e W S parity)
 (hq:ltP A S q)(hi:ltP A i T)(ho:leP A old T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hh:(M).bit (headAtI M q b n T i (srcLane3540 A P parity) old) W)
 (hc:pairAtI M W (cellAtI M q b n T i (srcLane3540 A P parity) old) (M).one):
 ∃rid,workI M q b n T i rid e W∧
 pairAtI M e (actionAtI M q b rid (srcLane3540 A P parity)) A.zero∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (srcLane3540 A P parity))) A.zero∧
 (M).bit (stateAtI M q b n T (sc M i) S) W:=by
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 have hv:(if parity then w2 else w0)=(M).one:=by
   cases parity
   · exact actualReadMatch3540 A P q b n T i W (num M 0) old w0 (numeralLt3532 A P 0 5 (by decide)) hShape ho hh hc hread.1
   · exact actualReadMatch3540 A P q b n T i W (num M 2) old w2 (numeralLt3532 A P 2 5 (by decide)) hShape ho hh hc hread.2.2.1
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 obtain ⟨hDest,hwr,hmv⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4 hv
 obtain ⟨z,hz,hzBit,hRank⟩:=hnext
 have hActual:destRel3229 A P q b e W rid z:=⟨by rw [←scEq3005 A P];exact hz,
   fun k hk=>hRank k (lt_le A _ _ hk) ((strictPA3085 A P _ _).mpr hk)⟩
 have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
 have he:=codeDestCopies3237 A P q b e W W rid z S hTrace.static hTrace.static hr hActual hDest
 subst z
 exact ⟨rid,hwork,hwr,hmv,hzBit⟩
def zeroBitsD3548(W pos:PATerm):DFormula:=dand (.neg (bitD W pos)) (.neg (bitD W (.add pos (nTerm3101 1))))
def zeroBits3548(W pos:A.α):Prop:=¬(M).bit pos W∧¬(M).bit (sc M pos) W
include P in
theorem zeroBitsExact3548(ρ:A.Env)(W pos:PATerm):
 feval E ρ (zeroBitsD3548 W pos)↔zeroBits3548 A P (teval E ρ W) (teval E ρ pos):=by
 unfold zeroBitsD3548 zeroBits3548
 rw [Arithmetic.dand_eval]
 change ((¬feval E ρ (bitD W pos))∧¬feval E ρ (bitD W (.add pos (nTerm3101 1))))↔_
 rw [bitD_internal E H Q,bitD_internal E H Q]
 simp only [Arithmetic.teval,nTermEval3101 A P,sc]
 rw [show num M 1=(M).one from zero_add A C _]
 rfl
include P in
theorem zeroPair3548(W pos:A.α):pairAtI M W pos A.zero↔zeroBits3548 A P W pos:=by
 constructor
 · intro hz
   rcases hz with ⟨_,h0,h1⟩|⟨he,_,_⟩|⟨he,_,_⟩
   · exact ⟨h0,h1⟩
   · exact False.elim ((digitSeparation3269 A P).1 he)
   · exact False.elim ((digitSeparation3269 A P).2.1 he)
 · intro hz;exact Or.inl ⟨rfl,hz.1,hz.2⟩
def wipeOnesD3548(parity:Bool):DFormula:=.all (.imp (dlt (.var 0) (.var 1))
 (oneBitsD3346 (.var 9) (anyCellT3540 (.var 4) (.var 5) (.var 6) (.var 7)
    (.add (.var 8) (.var 2)) (nTerm3101 (if parity then 2 else 0)) (.succ (.var 0)))))
def wipeZerosD3548(parity:Bool):DFormula:=.all (.imp (dand (dlt (.var 1) (.var 0)) (dle (.var 0) (.var 7)))
 (zeroBitsD3548 (.var 9) (anyCellT3540 (.var 4) (.var 5) (.var 6) (.var 7)
    (.add (.var 8) (.var 2)) (nTerm3101 (if parity then 2 else 0)) (.var 0))))
def wipeCoreD3548(parity:Bool):DFormula:=dand
 (bitD (.var 7) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8)))
 (.ex (dand (.eq (.add (.var 0) (.var 1)) (.var 2))
  (dand (bitD (.var 8) (anyHeadT3540 (.var 3) (.var 4) (.var 5) (.var 6)
     (.add (.var 7) (.var 1)) (nTerm3101 (if parity then 2 else 0)) (.var 0)))
   (dand (twoBitsD3346 (.var 8) (anyCellT3540 (.var 3) (.var 4) (.var 5) (.var 6)
     (.add (.var 7) (.var 1)) (nTerm3101 (if parity then 2 else 0)) .zero))
     (dand (wipeOnesD3548 parity) (wipeZerosD3548 parity))))))
def wipeD3548(parity:Bool):DFormula:=.imp (dle (.var 0) (.var 1)) (wipeCoreD3548 parity)
def wipeEnv3548(x q b n T start W S:A.α):A.Env:=
 fun i=>if i=0 then x else if i=1 then q else if i=2 then b else if i=3 then n else if i=4 then T
 else if i=5 then start else if i=6 then W else S
def WipeCore3548(k x q b n T start W S:A.α)(parity:Bool):Prop:=
 (M).bit (stateAtI M q b n T (A.add start k) S) W∧
 ∃p,A.add p k=x∧(M).bit (headAtI M q b n T (A.add start k) (srcLane3540 A P parity) p) W∧
 twoBits3346 A P W (cellAtI M q b n T (A.add start k) (srcLane3540 A P parity) A.zero)∧
 (∀r,ltP A r p→ oneBits3346 A P W (cellAtI M q b n T (A.add start k) (srcLane3540 A P parity) (A.succ r)))∧
 ∀r,ltP A p r→leP A r T→ zeroBits3548 A P W (cellAtI M q b n T (A.add start k) (srcLane3540 A P parity) r)
include P in
theorem wipeExact3548(k x q b n T start W S:A.α)(parity:Bool):
 feval E (Arithmetic.push k (wipeEnv3548 A x q b n T start W S)) (wipeD3548 parity)↔
 (leP A k x→WipeCore3548 A P k x q b n T start W S parity):=by
 unfold wipeD3548
 change (feval E _ (dle _ _)→feval E _ (wipeCoreD3548 parity))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 unfold wipeCoreD3548 WipeCore3548
 simp only [Arithmetic.dand_eval]
 rw [bitD_internal E H Q,stateTExact3346 A P]
 apply and_congr Iff.rfl
 change (∃p,feval E _ (dand _ _))↔_
 apply exists_congr
 intro p
 simp only [Arithmetic.dand_eval]
 rw [bitD_internal E H Q,anyHeadExact3540 A P,twoBitsExact3346 A P,anyCellExact3540 A P,
     nTermEval3101 A P]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr
 · unfold wipeOnesD3548
   change (∀r,feval E _ (dlt _ _)→feval E _ (oneBitsD3346 _ _))↔_
   apply forall_congr'
   intro r
   rw [Arithmetic.dlt_eval E H,oneBitsExact3346 A P,anyCellExact3540 A P,nTermEval3101 A P]
   rfl
 · unfold wipeZerosD3548
   change (∀r,feval E _ (dand _ _)→feval E _ (zeroBitsD3548 _ _))↔_
   apply forall_congr'
   intro r
   rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,zeroBitsExact3548 A P,anyCellExact3540 A P,nTermEval3101 A P]
   exact ⟨fun h h1 h2=>h ⟨h1,h2⟩,fun h hh=>h hh.1 hh.2⟩
include P in
theorem wipeAdvance3548(k x q b n T start e W F S:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:WipeTable3548 A P q b e W S parity)
 (hq:ltP A S q)(hk:ltP A k x)(hTime:leP A (A.add start x) T)(hSize:leP A x T)
 (h:WipeCore3548 A P k x q b n T start W S parity):WipeCore3548 A P (A.succ k) x q b n T start W S parity:=by
 let row:=A.add start k
 have hi:ltP A row T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hk) hTime
 obtain ⟨hst,p,he,hh,hMarker,hOne,hZero⟩:=h
 have hpx:leP A p x:=⟨k,he⟩
 have hp:leP A p T:=le_trans A C _ _ _ hpx hSize
 have hpne:p≠A.zero:=by
   intro heq;rw [heq,zero_add A C] at he
   rw [he] at hk
   exact lt_not_le A C _ _ hk (le_refl A C _)
 obtain ⟨pre,hpre⟩:=(zero_or_succ A C p).resolve_left hpne
 have hprelt:ltP A pre p:=by rw [hpre];exact lt_self_succ A C _
 have hCell:pairAtI M W (cellAtI M q b n T row (srcLane3540 A P parity) p) (M).one:=by
   rw [hpre]
   exact (onePair3540 A P _ _).mpr (hOne pre hprelt)
 obtain ⟨rid,hw,hwr,hmv,hstate⟩:=actualWipeSelected3548 A P q b n T e W F row S p parity hTrace hTable hq hi hp hst hh hCell
 have hpre':p=sc M pre:=by rw [scEq3005 A P];exact hpre
 obtain ⟨_,hh',hwr',hkeep⟩:=overwriteLeft3338 A P q b n T row rid e W (srcLane3540 A P parity) p pre A.zero
   (srcLaneLegal3540 A P parity) (hTrace.shape row (lt_le A _ _ hi)) hw hp hh hpre' hwr hmv
 have hrow:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
 rw [hrow] at hh' hwr' hkeep hstate
 have hsum:A.add pre (A.succ k)=x:=by rw [(C).addS,←succ_add A C,←hpre,he]
 refine ⟨hstate,pre,hsum,hh',?_,?_,?_⟩
 · obtain ⟨h0,h1⟩:=hkeep A.zero (zero_le A C _) (Ne.symm hpne)
   exact ⟨h0.mp hMarker.1,fun hb=>hMarker.2 (h1.mpr hb)⟩
 · intro r hr
   have hrl:ltP A r p:=lt_trans A C _ _ _ hr hprelt
   have hrp:leP A (A.succ r) pre:=(succ_le_lt A C _ _).mpr hr
   have hrt:leP A (A.succ r) T:=le_trans A C _ _ _ hrp (le_trans A C _ _ _ (lt_le A _ _ hprelt) hp)
   have hne:A.succ r≠p:=by
     intro heq;exact lt_not_le A C _ _ hprelt (heq ▸ hrp)
   obtain ⟨h0,h1⟩:=hkeep _ hrt hne
   exact ⟨fun hb=>(hOne r hrl).1 (h0.mpr hb),h1.mp (hOne r hrl).2⟩
 · intro r hr hrt
   by_cases heq:r=p
   · rw [heq];exact (zeroPair3548 A P _ _).mp hwr'
   · have hpr:leP A p r:=by rw [hpre];exact (succ_le_lt A C _ _).mpr hr
     rcases (le_lt_or_eq A C _ _).mp hpr with hh|hh
     · obtain ⟨h0,h1⟩:=hkeep _ hrt heq
       exact ⟨fun hb=>(hZero r hh hrt).1 (h0.mpr hb),fun hb=>(hZero r hh hrt).2 (h1.mpr hb)⟩
     · exact False.elim (heq hh.symm)
include P in
theorem actualWipeSweep3548(x q b n T start e W F S:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:WipeTable3548 A P q b e W S parity)
 (hq:ltP A S q)(hTime:leP A (A.add start x) T)(hSize:leP A x T)
 (hInit:WipeCore3548 A P A.zero x q b n T start W S parity):
 WipeCore3548 A P x x q b n T start W S parity:=by
 let ρ:=wipeEnv3548 A x q b n T start W S
 have hb:feval E (Arithmetic.push A.zero ρ) (wipeD3548 parity):=(wipeExact3548 A P _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hInit)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (wipeD3548 parity)):
   feval E (Arithmetic.push (A.succ k) ρ) (wipeD3548 parity):=by
   apply (wipeExact3548 A P _ _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k x:=(succ_le_lt A C _ _).mp hle
   exact wipeAdvance3548 A P k x q b n T start e W F S parity hTrace hTable hq hlt hTime hSize
     ((wipeExact3548 A P _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 exact (wipeExact3548 A P _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C (wipeD3548 parity) ρ hb hs x) (le_refl A C _)
#print axioms actualWipeSelected3548
#print axioms zeroBitsExact3548
#print axioms zeroPair3548
#print axioms wipeExact3548
#print axioms wipeAdvance3548
#print axioms actualWipeSweep3548
end ATG.PAResearch.D3548
