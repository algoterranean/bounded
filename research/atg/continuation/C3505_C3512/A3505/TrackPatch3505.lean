import MixedGrid3505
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

noncomputable def writeDigits3505(V:A.α→A.α→A.α)(old:A.α)(j wr:Nat):A.α→A.α→A.α:=
 patchScratch3468 A (patchScratch3468 A V (gridPos3452 A P old j 0) (num M (wr/2)))
   (gridPos3452 A P old j 1) (num M (wr%2))

-- Exactly the actual ordered writes: high, low, clear old head, set
-- new head. In the stationary/clamped case old=new, marker is restored.
noncomputable def trackPatch3505(V:A.α→A.α→A.α)(old new:A.α)(j wr:Nat):A.α→A.α→A.α:=
 patchScratch3468 A (patchScratch3468 A (writeDigits3505 A P V old j wr) (gridPos3452 A P old j 2) A.zero)
   (gridPos3452 A P new j 2) (num M 1)

include P in
theorem positionEq3505(c d:A.α)(j k p r:Nat)(hj:j<5)(hk:k<5)(hp:p<3)(hr:r<3):
 (gridPos3452 A P c j p=gridPos3452 A P d k r)↔c=d∧j=k∧p=r:=by
 constructor
 · exact gridPosInject3452 A P c d j k p r hj hk hp hr
 · rintro ⟨rfl,rfl,rfl⟩;rfl

include P in
theorem trackPatchOther3505(V:A.α→A.α→A.α)(old new x:A.α)(j wr:Nat)
 (h0:x≠gridPos3452 A P old j 0)(h1:x≠gridPos3452 A P old j 1)
 (h2:x≠gridPos3452 A P old j 2)(h3:x≠gridPos3452 A P new j 2):
 trackPatch3505 A P V old new j wr (num M 0) x=V (num M 0) x:=by
 simp [trackPatch3505,writeDigits3505,patchScratch3468,h0,h1,h2,h3,show num M 0=A.zero by rfl]

include P in
theorem trackPatchQuery3505(V:A.α→A.α→A.α)(old new x:A.α)(j wr:Nat):
 trackPatch3505 A P V old new j wr (num M 1) x=V (num M 1) x:=by
 have hn:num M 1≠A.zero:=by intro h;have hh:=numInj2981 A P (show num M 1=num M 0 from h);omega
 simp [trackPatch3505,writeDigits3505,patchScratch3468,hn]

include P in
theorem trackPatchStay3505(V:A.α→A.α→A.α)(old:A.α)(j wr:Nat):
 trackPatch3505 A P V old old j wr=
 patchScratch3468 A (writeDigits3505 A P V old j wr) (gridPos3452 A P old j 2) (num M 1):=by
 funext k x
 by_cases h:k=A.zero∧x=gridPos3452 A P old j 2 <;> simp [trackPatch3505,patchScratch3468,h]

include P in
theorem trackPatchDigits3505(V:A.α→A.α→A.α)(old new c:A.α)(j wr:Nat)(hj:j<5)
 (hMark:V (num M 0) (gridPos3452 A P c j 2)=(if c=old then num M 1 else A.zero)):
   trackPatch3505 A P V old new j wr (num M 0) (gridPos3452 A P c j 0)=
     (if c=old then num M (wr/2) else V (num M 0) (gridPos3452 A P c j 0)) ∧
   trackPatch3505 A P V old new j wr (num M 0) (gridPos3452 A P c j 1)=
     (if c=old then num M (wr%2) else V (num M 0) (gridPos3452 A P c j 1)) ∧
   trackPatch3505 A P V old new j wr (num M 0) (gridPos3452 A P c j 2)=
     (if c=new then num M 1 else A.zero):=by
 have h0:∀(d:A.α)(p r:Nat),p<3 → r<3 → ((gridPos3452 A P c j p=gridPos3452 A P d j r)↔c=d∧p=r):=by
   intro d p r hp hr
   rw [positionEq3505 A P c d j j p r hj hj hp hr]
   simp
 have he00:=h0 old 0 0 (by decide) (by decide)
 have he01:=h0 old 0 1 (by decide) (by decide)
 have he02:=h0 old 0 2 (by decide) (by decide)
 have he0n:=h0 new 0 2 (by decide) (by decide)
 have he10:=h0 old 1 0 (by decide) (by decide)
 have he11:=h0 old 1 1 (by decide) (by decide)
 have he12:=h0 old 1 2 (by decide) (by decide)
 have he1n:=h0 new 1 2 (by decide) (by decide)
 have he20:=h0 old 2 0 (by decide) (by decide)
 have he21:=h0 old 2 1 (by decide) (by decide)
 have he22:=h0 old 2 2 (by decide) (by decide)
 have he2n:=h0 new 2 2 (by decide) (by decide)
 simp [trackPatch3505,writeDigits3505,patchScratch3468,show num M 0=A.zero by rfl,
   he00,he01,he02,he0n,he10,he11,he12,he1n,he20,he21,he22,he2n,hMark]
 by_cases hn:c=new <;> by_cases ho:c=old <;> simp_all <;> exact hMark

-- Unrelated track addresses cannot alias any write in the selected
-- track, by actual grid position injectivity.
include P in
theorem trackPatchOtherTrack3505(V:A.α→A.α→A.α)(old new c:A.α)(j k p wr:Nat)
 (hj:j<5)(hk:k<5)(hp:p<3)(hne:k≠j):
 trackPatch3505 A P V old new j wr (num M 0) (gridPos3452 A P c k p)=V (num M 0) (gridPos3452 A P c k p):=by
 apply trackPatchOther3505 A P
 all_goals intro he
 all_goals exact hne (gridPosInject3452 A P _ _ _ _ _ _ hk hj hp (by decide) he).2.1

-- General boundary or tail address is never an interior selected cell.
include P in
theorem trackPatchOutside3505(V:A.α→A.α→A.α)(old new cols x:A.α)(j wr:Nat)
 (hj:j<5)(hold:ltP A old cols)(hnew:ltP A new cols)
 (hx:x=A.zero∨leP A (gridEnd3452 A P cols) x):
 trackPatch3505 A P V old new j wr (num M 0) x=V (num M 0) x:=by
 have hn:∀c p,ltP A c cols→p<3→x≠gridPos3452 A P c j p:=by
   intro c p hc hp he
   obtain ⟨hh,hh'⟩:=gridPosBound3452 A P c cols j p hc hj hp
   rcases hx with hz|hb
   · rw [←he,hz] at hh;exact lt_irrefl A C _ hh
   · rw [←he] at hh';exact (lt_not_le A C _ _ hh') hb
 exact trackPatchOther3505 A P V old new x j wr (hn old 0 hold (by decide)) (hn old 1 hold (by decide)) (hn old 2 hold (by decide)) (hn new 2 hnew (by decide))

-- Actual final scratch function after one native track macro matches
-- the mixed grid with one additional processed track. Conditions are
-- precisely the output of mixedTrackPacket3505 on old/new original
-- records, not independent next-grid hypotheses.
include P in
theorem applyTrackPatch3505(q b n T i W cols old new:A.α)(V:A.α→A.α→A.α)(j wr:Nat)
 (hj:j<5)(hold:ltP A old cols)(hnew:ltP A new cols)
 (hm:MixedGrid3505 A P q b n T i W cols j (V (num M 0)))
 (hfields:∀c,ltP A c cols→
     V (num M 0) (gridPos3452 A P c j 2)=(if c=old then num M 1 else A.zero)∧
     bitTrit3452 A P ((M).bit (headAtI M q b n T (A.succ i) (num M j) c) W)=(if c=new then num M 1 else A.zero)∧
     bitTrit3452 A P ((M).bit (cellAtI M q b n T (A.succ i) (num M j) c) W)=
        (if c=old then num M (wr/2) else V (num M 0) (gridPos3452 A P c j 0))∧
     bitTrit3452 A P ((M).bit (sc M (cellAtI M q b n T (A.succ i) (num M j) c)) W)=
        (if c=old then num M (wr%2) else V (num M 0) (gridPos3452 A P c j 1))):
 MixedGrid3505 A P q b n T i W cols (j+1) (trackPatch3505 A P V old new j wr (num M 0)):=by
 have hOut:∀x,x=A.zero∨leP A (gridEnd3452 A P cols) x→
     trackPatch3505 A P V old new j wr (num M 0) x=V (num M 0) x:=
   fun x hx=>trackPatchOutside3505 A P V old new cols x j wr hj hold hnew hx
 refine ⟨(hOut _ (Or.inl rfl)).trans hm.1,(hOut _ (Or.inr (le_refl A C _))).trans hm.2.1,?_,?_⟩
 · intro k hk c hc
   by_cases he:k=j
   · subst k
     obtain ⟨hm0,hm1,hm2,hm3⟩:=hfields c hc
     obtain ⟨p0,p1,p2⟩:=trackPatchDigits3505 A P V old new c j wr hj hm0
     rw [if_pos (Nat.lt_succ_self j)]
     exact ⟨p0.trans hm2.symm,p1.trans hm3.symm,p2.trans hm1.symm⟩
   · have heq:(if k<j+1 then A.succ i else i)=(if k<j then A.succ i else i):=by
       by_cases h:k<j
       · rw [if_pos h,if_pos (by omega)]
       · rw [if_neg h,if_neg (by omega)]
     rw [heq]
     obtain ⟨h0,h1,h2⟩:=hm.2.2.1 k hk c hc
     exact ⟨(trackPatchOtherTrack3505 A P V old new c j k 0 wr hj hk (by decide) he).trans h0,
       (trackPatchOtherTrack3505 A P V old new c j k 1 wr hj hk (by decide) he).trans h1,
       (trackPatchOtherTrack3505 A P V old new c j k 2 wr hj hk (by decide) he).trans h2⟩
 · intro x hx
   exact (hOut _ (Or.inr (lt_le A _ _ hx))).trans (hm.2.2.2 x hx)

#print axioms positionEq3505
#print axioms trackPatchOther3505
#print axioms trackPatchQuery3505
#print axioms trackPatchStay3505
#print axioms trackPatchDigits3505
#print axioms trackPatchOtherTrack3505
#print axioms trackPatchOutside3505
#print axioms applyTrackPatch3505
end ATG.PAResearch.A3505
