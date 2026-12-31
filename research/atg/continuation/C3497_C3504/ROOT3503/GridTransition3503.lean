import SourceTrack3503
import GridRead3452
import RowEqual3269
namespace ATG.PAResearch.ROOT3503
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.PAResearch.D3452
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem pairTritDigits3503(W p:A.α)(v:Nat)(hv:v<3)(hp:pairAtI M W p (num M v)):
 bitTrit3452 A P ((M).bit p W)=num M (v/2)∧bitTrit3452 A P ((M).bit (sc M p) W)=num M (v%2):=by
 have hne:∀x y:Nat,x≠y→num M x≠num M y:=fun x y hn he=>hn (numInj2981 A P he)
 have ho:(M).one=num M 1:=(zero_add A C _).symm
 interval_cases v
 · rcases hp with ⟨_,hH,hL⟩|⟨hE,_,_⟩|⟨hE,_,_⟩
   · simp [bitTrit3452,hH,hL,show num M 0=A.zero by rfl]
   · rw [ho] at hE;exact False.elim (hne 0 1 (by decide) hE)
   · exact False.elim (hne 0 2 (by decide) hE)
 · rcases hp with ⟨hE,_,_⟩|⟨_,hH,hL⟩|⟨hE,_,_⟩
   · exact False.elim (hne 1 0 (by decide) hE)
   · simp [bitTrit3452,hH,hL,show num M 0=A.zero by rfl]
   · exact False.elim (hne 1 2 (by decide) hE)
 · rcases hp with ⟨hE,_,_⟩|⟨hE,_,_⟩|⟨_,hH,hL⟩
   · exact False.elim (hne 2 0 (by decide) hE)
   · rw [ho] at hE;exact False.elim (hne 2 1 (by decide) hE)
   · simp [bitTrit3452,hH,hL,show num M 0=A.zero by rfl]

-- Exact desired next source-grid cells: two selected write digits and
-- one marker at the moved/clamped head, every other digit old. This is
-- the source-side target for the actual physical write/move macros.
include P in
theorem gridTrackTransition3503(q b n T i rid E W cols:A.α)(V:A.α→A.α)(j:Nat)(hj:j<5)
 (hcols:ltP A (A.succ i) cols)(hcut:∀c,ltP A c cols→leP A c T)
 (hgrid:GridMatches3452 A P q b n T i W cols V)
 (hcur:shapeI2997 M q b n T i W)(hnxt:shapeI2997 M q b n T (A.succ i) W)
 (hwork:workI M q b n T i rid E W):
 ∃old new, ∃wr mv:Nat, wr<3∧mv<3∧ltP A old cols∧ltP A new cols∧
   (M).bit (headAtI M q b n T i (num M j) old) W∧
   (M).bit (headAtI M q b n T (A.succ i) (num M j) new) W∧
   pairAtI M E (actionAtI M q b rid (num M j)) (num M wr)∧
   pairAtI M E (actionAtI M q b rid (num M (6+j))) (num M mv)∧
   ((mv=0∧((old=A.zero∧new=A.zero)∨old=A.succ new))∨(mv=1∧old=new)∨(mv=2∧new=A.succ old))∧
   (∀c,ltP A c cols→
     V (gridPos3452 A P c j 2)=(if c=old then num M 1 else A.zero)∧
     bitTrit3452 A P ((M).bit (headAtI M q b n T (A.succ i) (num M j) c) W)=(if c=new then num M 1 else A.zero)∧
     bitTrit3452 A P ((M).bit (cellAtI M q b n T (A.succ i) (num M j) c) W)=
        (if c=old then num M (wr/2) else V (gridPos3452 A P c j 0))∧
     bitTrit3452 A P ((M).bit (sc M (cellAtI M q b n T (A.succ i) (num M j) c)) W)=
        (if c=old then num M (wr%2) else V (gridPos3452 A P c j 1))):=by
 have hj':ltP A (num M j) (num M 5):=by
   rw [numSucc2973 A P 4]; exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
 have hjb:=lt_le A _ _ hj'
 have hjl:ltI M (num M j) (num M 5):=(strictPA3085 A P _ _).mpr hj'
 obtain ⟨old,new,w,m,hoT,hnT,hoi,hni,_,ho,hn,hw,hwrite,hm,hmove,hcases,hcells⟩:=
   selectedWorkTrack3503 A P q b n T i rid E W (num M j) hj' hcur hnxt hwork
 obtain ⟨wr,hw',hwEq⟩:=finiteIndex2973 A P w 2 hw
 obtain ⟨mv,hm',hmEq⟩:=finiteIndex2973 A P m 2 hm
 subst w;subst m
 have hmove':pairAtI M E (actionAtI M q b rid (num M (6+j))) (num M mv):=by
   rw [numAdd2973 A P];exact hmove
 have hcases':(mv=0∧((old=A.zero∧new=A.zero)∨old=A.succ new))∨
     (mv=1∧old=new)∨(mv=2∧new=A.succ old):=by
   rcases hcases with ⟨h,hc⟩|⟨h,hc⟩|⟨h,hc⟩
   · exact Or.inl ⟨numInj2981 A P h,hc⟩
   · exact Or.inr (Or.inl ⟨numInj2981 A P (h.trans (zero_add A C _).symm),hc⟩)
   · exact Or.inr (Or.inr ⟨numInj2981 A P h,hc⟩)
 refine ⟨old,new,wr,mv,by omega,by omega,le_lt_trans A C _ _ _ hoi (lt_trans A C _ _ _ (lt_self_succ A C _) hcols),le_lt_trans A C _ _ _ hni hcols,
    ho,hn,hwrite,hmove',hcases',?_⟩
 obtain ⟨⟨p,_,_,hp⟩,_⟩:=hcur.2.2 _ hjb hjl
 obtain ⟨⟨p',_,_,hp'⟩,_⟩:=hnxt.2.2 _ hjb hjl
 have he:old=p:=(hp old hoT).mp ho
 have he':new=p':=(hp' new hnT).mp hn
 intro c hc
 obtain ⟨hgH,hgL,hgM⟩:=hgrid.2.2.1 c j hc hj
 have hTc:=hcut c hc
 have hOld:(M).bit (headAtI M q b n T i (num M j) c) W↔c=old:=by rw [he];exact hp c hTc
 have hNew:(M).bit (headAtI M q b n T (A.succ i) (num M j) c) W↔c=new:=by rw [he'];exact hp' c hTc
 refine ⟨?_,?_,?_⟩
 · rw [hgM,show ((M).bit (headAtI M q b n T i (num M j) c) W)=(c=old) from propext hOld]
   unfold bitTrit3452; rfl
 · rw [show ((M).bit (headAtI M q b n T (A.succ i) (num M j) c) W)=(c=new) from propext hNew]
   unfold bitTrit3452;rfl
 · obtain ⟨v,_,hpair,hpair'⟩:=hcells c hTc
   by_cases hcold:c=old
   · simp only [if_pos hcold] at hpair' ⊢
     exact pairTritDigits3503 A P _ _ wr (by omega) hpair'
   · simp only [if_neg hcold] at hpair' ⊢
     obtain ⟨hH,hL⟩:=pairBits3269 A P W W _ _ _ hpair hpair'
     rw [hgH,hgL,show ((M).bit (cellAtI M q b n T (A.succ i) (num M j) c) W)=
       ((M).bit (cellAtI M q b n T i (num M j) c) W) from propext hH.symm,
       show ((M).bit (sc M (cellAtI M q b n T (A.succ i) (num M j) c)) W)=
       ((M).bit (sc M (cellAtI M q b n T i (num M j) c)) W) from propext hL.symm]
     exact ⟨rfl,rfl⟩

#print axioms pairTritDigits3503
#print axioms gridTrackTransition3503
end ATG.PAResearch.ROOT3503
