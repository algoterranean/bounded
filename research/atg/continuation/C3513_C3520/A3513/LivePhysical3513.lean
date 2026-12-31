import LiveRows3505
import MergedVirtual3499
import ArrivalSide3499
namespace ATG.PAResearch.A3513
open ATG.PAResearch.A3505
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3444
open ATG.PAResearch.D3436 ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.Z3499
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.ROOT3455 ATG.PAResearch.Z3443
open ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem virtualSideUnique3513(n h:A.α)(s z:Nat)
 (hs:VirtualSide3444 A n h s)(hz:VirtualSide3444 A n h z):s=z:=by
 rcases hs with ⟨rfl,h0⟩|⟨rfl,hp,hb⟩|⟨rfl,he⟩
 <;> rcases hz with ⟨rfl,h0'⟩|⟨rfl,hp',hb'⟩|⟨rfl,he'⟩
 · rfl
 · rw [h0] at hp';exact False.elim (lt_irrefl A C _ hp')
 · rw [h0] at he';exact False.elim ((C).noZero _ he'.symm)
 · rw [h0'] at hp;exact False.elim (lt_irrefl A C _ hp)
 · rfl
 · rw [he'] at hb;exact False.elim (lt_not_le A C _ _ (lt_self_succ A C _) hb)
 · rw [h0'] at he;exact False.elim ((C).noZero _ he.symm)
 · rw [he] at hb';exact False.elim (lt_not_le A C _ _ (lt_self_succ A C _) hb')
 · rfl

-- Exact silent physical step retaining origin scratch and all cells,
-- with actual query movement and selected literal row.
include P in
theorem livePreserve3513(q b E0 R n T i e W F h h' k x:A.α)(v:Nat)(c:RowVals A)(V:A.α→A.α→A.α)
 (ctx:CoreCtx3452 A P q b E0 R n T e W F)(ht:ltP A i T)
 (hx:ltP A x (coreCnt A P q))(hd:ltP A c.d (coreCnt A P q))(hv:v<3)
 (hc:CoreRel A P (wrapParams A P q b E0 R) x (num M 2) (num M v) c)
 (hsilent:c.out=A.zero)(him:c.im=num M 1)(hw0:c.w0=num M 2)(hw1:c.w1=num M v)(hm0:c.m0=num M 1)
 (hm1:moveI M h h' c.m1)
 (hf:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i (A.add (num M 67) x)
   (A.succ n) W (cursorHeads3468 A A.zero h) V)
 (hW:V (num M 0) A.zero=num M 2)(hV:V (num M 1) h=num M v)
 (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
 SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) (A.add (num M 67) c.d)
   (A.succ n) W (cursorHeads3468 A A.zero h') V∧
 (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T (sc M i) k) W:=by
 have hn:num M 1≠A.zero:=by intro he;have hh:=numInj2981 A P (show num M 1=num M 0 from he);omega
 let H:=cursorHeads3468 A A.zero h
 let H':=cursorHeads3468 A A.zero h'
 have hm:∀j,ltP A j (num M 2)→moveI M (H j) (H' j) (dynMv A c j):=by
   intro j hj;rcases finiteTape A P j hj with rfl|rfl
   · simp [H,H',cursorHeads3468,dynMv,hm0]
     exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
   · simpa [H,H',cursorHeads3468,dynMv,hn] using hm1
 have hnew:∀j p,ltP A j (num M 2)→leP A p T→(p=H j→V j p=dynWr A c j)∧(p≠H j→V j p=V j p):=by
   intro j p hj hp;refine ⟨?_,fun _=>rfl⟩
   intro he;subst p;rcases finiteTape A P j hj with rfl|rfl
   · simpa [H,cursorHeads3468,dynWr,hw0,show num M 0=A.zero by rfl] using hW
   · simpa [H,cursorHeads3468,dynWr,hw1,hn] using hV
 obtain ⟨hnxt,hout,_⟩:=silentCoreStep3452 A P q b E0 R n T i e W F (A.succ n) k x (num M 3) (num M 2) (num M v) c H H' V V
   ctx ht hx hd (numeralLt A P 3 4 (by decide)) (numeralLt A P 2 3 (by decide)) (numeralLt A P v 3 hv) hc hsilent him hf
   (by rw [scEq3005 A P];exact le_refl A C _) (Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩))
   (by simpa [H,cursorHeads3468,show num M 0=A.zero by rfl] using hW)
   (by simpa [H,cursorHeads3468,hn] using hV) hm hnew hk hOut
 exact ⟨hnxt,hout⟩

-- From the actual live source destination and actual input move, enter
-- precise next phase1 in one/two physical rows, including side-change.
include P in
theorem liveSelected3513(q b E0 R n T i e W F mx K U r len B U0 k rid z h h':A.α)(side next:Fin 3)(mv:Nat)
 (V:A.α→A.α→A.α)(ctx:CoreCtx3452 A P q b E0 R n T e W F)(hpaid:ltP A (A.succ i) T)
 (hrid:ltP A rid (A.mul (num M 972) q))(hz:ltP A z q)(hm:mv<3)
 (hd:destRel3229 A P q b E0 R rid z)(hact:pairAtI M E0 (actionAtI M q b rid (num M 5)) (num M mv))
 (hside:VirtualSide3444 A (A.add K len) h side.val)(hnext:VirtualSide3444 A (A.add K len) h' next.val)
 (hmove:inputMoveI M h h' (num M mv) (sc M (A.add K len)))
 (hr:leP A r mx)(hcat:MarkedConcat3443 A P K len U B U0)
 (hV:∀p,V (num M 1) p=ClearV A P mx K U r len B (num M 1) p)(hW:V (num M 0) A.zero=num M 2)
 (hf:SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i
   (coreOrdinal3468 A P q rid side.val 26 0) (A.succ n) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h)) V)
 (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T i k) W):
 ∃row,(row=A.succ i∨row=A.succ (A.succ i))∧
 SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T row (coreOrdinal3468 A P q z next.val 1 0)
   (A.succ n) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h')) V∧
 (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n T row k) W:=by
 let H:=A.add (A.succ mx) h
 let H':=A.add (A.succ mx) h'
 obtain ⟨v,hv,hgood,hread,_⟩:=mergedVirtualRead3499 A P mx K U r len B U0 h side.val hr hcat hside
 have hreadV:V (num M 1) H=num M v:=(hV H).trans hread
 obtain ⟨v',hv',hgood',hread',_⟩:=mergedVirtualRead3499 A P mx K U r len B U0 h' next.val hr hcat hnext
 have hreadV':V (num M 1) H'=num M v':=(hV H').trans hread'
 have ht:ltP A i T:=lt_trans A C _ _ _ (lt_self_succ A C i) hpaid
 have hx:=phaseLive3468 A P q rid side 26 0 ⟨by decide,hrid⟩
 obtain ⟨hphys,hstay⟩:=mergedVirtualMove3499 A P mx (A.add K len) h h' side.val mv hm hside hmove
 have hc:=liveFinishCore3505 A P (wrapParams A P q b E0 R) rid z side mv v hrid hz hv hm hgood hd hact
 by_cases hmov:moving3499 side.val mv=true
 · have hm0:mv=0∨mv=2:=by
     have hn:mv≠1:=by intro he;subst mv;simp [moving3499] at hmov
     omega
   obtain ⟨m:Fin 2,he⟩:∃m:Fin 2,mv=2*m.val:=by
     rcases hm0 with rfl|rfl
     · exact ⟨0,rfl⟩
     · exact ⟨1,rfl⟩
   subst mv
   simp only [liveFinishRow3505,hmov,if_true] at hc
   let c:RowVals A:=⟨arriveOrd3499 A P q z (2*m.val),num M 2,num M v,num M 1,num M 1,num M (2*m.val),A.zero⟩
   have hp:moveI M H H' (num M (2*m.val)):=by
     change moveI M H H' (num M (if moving3499 side.val (2*m.val) then 2*m.val else 1)) at hphys
     simpa only [hmov,if_true] using hphys
   have h0:=livePreserve3513 A P q b E0 R n T i e W F H H' k _ v c V ctx ht hx
     (shapeAddressBound A P q _ (.arrive m z) (liveArriveShape3505 A P q z m hz)) hv hc rfl rfl rfl rfl rfl hp hf hW hreadV hk hOut
   have hsEq:=arrivalSideExact3499 A P (A.add K len) h h' m side.val next.val v' hside hnext hgood' hmov hmove
   let c':=liveArrivalRow3505 A P q z m.val v'
   have hbound:ltP A c'.d (coreCnt A P q):=by
     change ltP A (liveBoundaryOrd3505 A P q z (arrivalSide3499 (2*m.val) v')) _
     rw [hsEq,liveBoundaryEq3505 A P]
     exact phaseLive3468 A P q z next 1 0 ⟨by decide,hz⟩
   have hArrive:=liveArrivalCore3505 A P (wrapParams A P q b E0 R) z m v' hz hv'
   have hp':moveI M H' H' (num M 1):=Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
   have h1:=livePreserve3513 A P q b E0 R n T (sc M i) e W F H' H' k _ v' c' V ctx
     (by simpa [scEq3005 A P] using hpaid) (shapeAddressBound A P q _ (.arrive m z) (liveArriveShape3505 A P q z m hz)) hbound hv' hArrive
     rfl rfl rfl rfl rfl hp' h0.1 hW hreadV' hk h0.2
   have he:c'.d=phaseOrdinal3444 A P q z next.val 1 0:=by
     change liveBoundaryOrd3505 A P q z (arrivalSide3499 (2*m.val) v')=_
     rw [hsEq,liveBoundaryEq3505 A P]
   rw [he,scEq3005 A P,scEq3005 A P] at h1
   exact ⟨_,Or.inr rfl,h1.1,h1.2⟩
 · have hstop:moving3499 side.val mv=false:=Bool.eq_false_iff.mpr hmov
   have hh:h=h':=hstay hstop
   have hsideEq:side.val=next.val:=by
     subst h'
     exact virtualSideUnique3513 A P (A.add K len) h side.val next.val hside hnext
   simp only [liveFinishRow3505,hstop,if_false] at hc
   let c:RowVals A:=⟨liveBoundaryOrd3505 A P q z side.val,num M 2,num M v,num M 1,num M 1,num M 1,A.zero⟩
   have hb:ltP A c.d (coreCnt A P q):=by
     change ltP A (liveBoundaryOrd3505 A P q z side.val) _
     rw [liveBoundaryEq3505 A P]
     exact phaseLive3468 A P q z side 1 0 ⟨by decide,hz⟩
   have hp:moveI M H H' (num M 1):=by
     change moveI M H H' (num M (if moving3499 side.val mv then mv else 1)) at hphys
     simpa only [hstop,if_false] using hphys
   have h0:=livePreserve3513 A P q b E0 R n T i e W F H H' k _ v c V ctx ht hx hb hv hc rfl rfl rfl rfl rfl hp hf hW hreadV hk hOut
   have he:c.d=phaseOrdinal3444 A P q z next.val 1 0:=by
     change liveBoundaryOrd3505 A P q z side.val=_
     rw [hsideEq,liveBoundaryEq3505 A P]
   rw [he,scEq3005 A P] at h0
   exact ⟨_,Or.inl rfl,h0.1,h0.2⟩
#print axioms livePreserve3513
#print axioms liveSelected3513
end ATG.PAResearch.A3513
