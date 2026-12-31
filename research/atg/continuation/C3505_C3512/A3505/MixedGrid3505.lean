import GridTransition3503
import AppendGrid3476
namespace ATG.PAResearch.A3505
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.ROOT3503
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxHeartbeats 15000000
set_option maxRecDepth 18000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The actual current scratch cells agree with the next source row on
-- every processed track, and the original source row on unprocessed
-- tracks. Positions and delimiters are the historical 15-wide grid.
def TrackMatches3505(q b n T i W cols:A.α)(j:Nat)(V:A.α→A.α):Prop:=
 ∀c,ltP A c cols→
   V (gridPos3452 A P c j 0)=bitTrit3452 A P ((M).bit (cellAtI M q b n T i (num M j) c) W)∧
   V (gridPos3452 A P c j 1)=bitTrit3452 A P ((M).bit (sc M (cellAtI M q b n T i (num M j) c)) W)∧
   V (gridPos3452 A P c j 2)=bitTrit3452 A P ((M).bit (headAtI M q b n T i (num M j) c) W)

def MixedGrid3505(q b n T i W cols:A.α)(done:Nat)(V:A.α→A.α):Prop:=
 V A.zero=num M 2∧V (gridEnd3452 A P cols)=num M 2∧
 (∀j,j<5→TrackMatches3505 A P q b n T (if j<done then A.succ i else i) W cols j V)∧
 ∀p,ltP A (gridEnd3452 A P cols) p→V p=A.zero

include P in
theorem mixedZero3505(q b n T i W cols:A.α)(V:A.α→A.α)
 (hg:GridMatches3452 A P q b n T i W cols V):
 MixedGrid3505 A P q b n T i W cols 0 V:=by
 refine ⟨hg.1,hg.2.1,?_,hg.2.2.2⟩
 intro j hj c hc
 simpa using hg.2.2.1 c j hc hj

include P in
theorem mixedFive3505(q b n T i W cols:A.α)(V:A.α→A.α)
 (hg:MixedGrid3505 A P q b n T i W cols 5 V):
 GridMatches3452 A P q b n T (A.succ i) W cols V:=by
 refine ⟨hg.1,hg.2.1,?_,hg.2.2.2⟩
 intro c j hc hj
 have ht:=hg.2.2.1 j hj
 rw [if_pos hj] at ht
 exact ht c hc

include P in
theorem mixedBinary3505(q b n T i W cols x:A.α)(done:Nat)(V:A.α→A.α)
 (hg:MixedGrid3505 A P q b n T i W cols done V)
 (hx:ltP A A.zero x)(hEnd:ltP A x (gridEnd3452 A P cols)):
 V x=A.zero∨V x=num M 1:=by
 obtain ⟨c,j,p,hc,hj,hp,rfl⟩:=gridPosCover3452 A P cols x hx hEnd
 obtain ⟨h0,h1,h2⟩:=hg.2.2.1 j hj c hc
 generalize (if j<done then A.succ i else i) = row at h0 h1 h2
 have he:p=0∨p=1∨p=2:=by omega
 rcases he with rfl|rfl|rfl
 · rw [h0];unfold bitTrit3452;split <;> simp
 · rw [h1];unfold bitTrit3452;split <;> simp
 · rw [h2];unfold bitTrit3452;split <;> simp

include P in
theorem mixedBounds3505(q b n T i W cols:A.α)(done:Nat)(V:A.α→A.α)
 (hg:MixedGrid3505 A P q b n T i W cols done V):
 V A.zero=num M 2∧V (gridEnd3452 A P cols)=num M 2∧
 (∀x,ltP A A.zero x→ltP A x (gridEnd3452 A P cols)→V x=A.zero∨V x=num M 1)∧
 (∀x,ltP A (gridEnd3452 A P cols) x→V x=A.zero)∧
 (∀x,∃v:Nat,v<3∧V x=num M v):=by
 refine ⟨hg.1,hg.2.1,(fun x hx hb=>mixedBinary3505 A P q b n T i W cols x done V hg hx hb),hg.2.2.2,?_⟩
 intro x
 rcases zero_or_pos A C x with rfl|hx
 · exact ⟨2,by decide,hg.1⟩
 rcases trichotomy A C x (gridEnd3452 A P cols) with h|h|h
 · rcases mixedBinary3505 A P q b n T i W cols x done V hg hx h with h0|h1
   · exact ⟨0,by decide,h0⟩
   · exact ⟨1,by decide,h1⟩
 · rw [h];exact ⟨2,by decide,hg.2.1⟩
 · exact ⟨0,by decide,hg.2.2.2 x h⟩

-- Current unprocessed track is literally equal to the original full
-- old grid on every one of its physical positions.
include P in
theorem mixedUnprocessed3505(q b n T i W cols:A.α)(j:Nat)(V G:A.α→A.α)
 (hm:MixedGrid3505 A P q b n T i W cols j V)(hg:GridMatches3452 A P q b n T i W cols G)(hj:j<5):
 ∀c,ltP A c cols→
   V (gridPos3452 A P c j 0)=G (gridPos3452 A P c j 0)∧
   V (gridPos3452 A P c j 1)=G (gridPos3452 A P c j 1)∧
   V (gridPos3452 A P c j 2)=G (gridPos3452 A P c j 2):=by
 intro c hc
 have ht:=hm.2.2.1 j hj
 rw [if_neg (Nat.lt_irrefl j)] at ht
 obtain ⟨v0,v1,v2⟩:=ht c hc
 obtain ⟨g0,g1,g2⟩:=hg.2.2.1 c j hc hj
 exact ⟨v0.trans g0.symm,v1.trans g1.symm,v2.trans g2.symm⟩

-- Derived moved head, actual source write and movement action, and all
-- current/next target digit equations in the currently active track.
-- No source-track hypotheses guessed from an external tape oracle.
include P in
theorem mixedTrackPacket3505(q b n T i rid E W cols:A.α)(V G:A.α→A.α)(j:Nat)(hj:j<5)
 (hcols:ltP A (A.succ i) cols)(hcut:∀c,ltP A c cols→leP A c T)
 (hgrid:GridMatches3452 A P q b n T i W cols G)
 (hm:MixedGrid3505 A P q b n T i W cols j V)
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
 obtain ⟨old,new,wr,mv,hwr,hmv,hold,hnew,hs,hs',hact,hmove,hcases,hfields⟩:=
   gridTrackTransition3503 A P q b n T i rid E W cols G j hj hcols hcut hgrid hcur hnxt hwork
 refine ⟨old,new,wr,mv,hwr,hmv,hold,hnew,hs,hs',hact,hmove,hcases,?_⟩
 intro c hc
 obtain ⟨v0,v1,v2⟩:=mixedUnprocessed3505 A P q b n T i W cols j V G hm hgrid hj c hc
 rw [v0,v1,v2]
 exact hfields c hc

#print axioms mixedZero3505
#print axioms mixedFive3505
#print axioms mixedBinary3505
#print axioms mixedBounds3505
#print axioms mixedUnprocessed3505
#print axioms mixedTrackPacket3505
end ATG.PAResearch.A3505
