import MixedGrid3505
import FirstTail3511
namespace ATG.PAResearch.A3505
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.ROOT3503
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open ATG.PAResearch.ROOT3511
open scoped Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- appendTape's real two marker writes extend the matched original grid
-- to one more column. The actual original source blank-tail theorem
-- supplies the three zero bits in the newly grown column.
include P in
theorem grownMatches3505(q b n T i W cols:A.α)(V:A.α→A.α→A.α)
 (hg:GridMatches3452 A P q b n T i W cols (V (num M 0)))
 (hblank:∀j,j<5→¬(M).bit (cellAtI M q b n T i (num M j) cols) W∧
    ¬(M).bit (sc M (cellAtI M q b n T i (num M j) cols)) W∧
    ¬(M).bit (headAtI M q b n T i (num M j) cols) W):
 GridMatches3452 A P q b n T i W (A.succ cols) (appendTape3476 A P cols V (num M 0)):=by
 obtain ⟨hleft,hright,hold,hnew,htail,_,_⟩:=appendGridFields3476 A P q b n T i W cols V hg
 refine ⟨hleft,hright,?_,htail⟩
 intro c j hc hj
 have hle:leP A c cols:=(lt_succ_le A C _ _).mp hc
 rcases (L2525.le_lt_or_eq A C _ _).mp hle with hl|he
 · obtain ⟨h0,h1,h2⟩:=hg.2.2.1 c j hl hj
   exact ⟨(hold _ (gridPosBound3452 A P c cols j 0 hl hj (by decide)).2).trans h0,
     (hold _ (gridPosBound3452 A P c cols j 1 hl hj (by decide)).2).trans h1,
     (hold _ (gridPosBound3452 A P c cols j 2 hl hj (by decide)).2).trans h2⟩
 · subst c
   have hp:∀p,p<3→appendTape3476 A P cols V (num M 0) (gridPos3452 A P cols j p)=A.zero:=by
     intro p hp
     apply hnew
     · unfold gridPos3452 gridEnd3452;exact add_ge_left A _ _
     · exact (gridPosBound3452 A P cols (A.succ cols) j p (lt_self_succ A C _) hj hp).2
   obtain ⟨h0,h1,h2⟩:=hblank j hj
   exact ⟨by simpa [bitTrit3452,h0] using hp 0 (by decide),
          by simpa [bitTrit3452,h1] using hp 1 (by decide),
          by simpa [bitTrit3452,h2] using hp 2 (by decide)⟩

-- Weaker physical grammar is maintained during a single track's
-- intermediate writes, even though the mixed old/new invariant is
-- temporarily suspended during high/low or marker clear/set.
def ScratchBounds3505(cols:A.α)(V:A.α→A.α):Prop:=
 V A.zero=num M 2∧V (gridEnd3452 A P cols)=num M 2∧
 (∀x,ltP A A.zero x→ltP A x (gridEnd3452 A P cols)→V x=A.zero∨V x=num M 1)∧
 ∀x,ltP A (gridEnd3452 A P cols) x→V x=A.zero

include P in
theorem mixedScratchBounds3505(q b n T i W cols:A.α)(done:Nat)(V:A.α→A.α)
 (hm:MixedGrid3505 A P q b n T i W cols done V):
 ScratchBounds3505 A P cols V:=by
 obtain ⟨h0,h1,hbin,htail,_⟩:=mixedBounds3505 A P q b n T i W cols done V hm
 exact ⟨h0,h1,hbin,htail⟩

include P in
theorem patchScratchBounds3505(cols p z:A.α)(V:A.α→A.α→A.α)
 (hb:ScratchBounds3505 A P cols (V (num M 0)))
 (hp:ltP A A.zero p)(hq:ltP A p (gridEnd3452 A P cols))
 (hz:z=A.zero∨z=num M 1):
 ScratchBounds3505 A P cols (patchScratch3468 A V p z (num M 0)):=by
 have h0:A.zero≠p:=fun he=>by rw [←he] at hp;exact lt_irrefl A C _ hp
 have h1:gridEnd3452 A P cols≠p:=fun he=>by rw [←he] at hq;exact lt_irrefl A C _ hq
 have hpatch(x:A.α):patchScratch3468 A V p z (num M 0) x=(if x=p then z else V (num M 0) x):=by
   simp [patchScratch3468,show num M 0=A.zero by rfl]
 refine ⟨?_,?_,?_,?_⟩
 · rw [hpatch,if_neg h0];exact hb.1
 · rw [hpatch,if_neg h1];exact hb.2.1
 · intro x hx ht
   rw [hpatch];split
   · exact hz
   · exact hb.2.2.1 x hx ht
 · intro x hx
   have hn:x≠p:=fun he=>by rw [he] at hx;exact lt_irrefl A C p (lt_trans A C _ _ _ hq hx)
   rw [hpatch,if_neg hn]
   exact hb.2.2.2 x hx

include P in
theorem scratchLegal3505(cols:A.α)(V:A.α→A.α)(hb:ScratchBounds3505 A P cols V):
 ∀x,∃v:Nat,v<3∧V x=num M v:=by
 intro x
 rcases zero_or_pos A C x with rfl|hx
 · exact ⟨2,by decide,hb.1⟩
 rcases trichotomy A C x (gridEnd3452 A P cols) with h|h|h
 · rcases hb.2.2.1 x hx h with h0|h1
   · exact ⟨0,by decide,h0⟩
   · exact ⟨1,by decide,h1⟩
 · rw [h];exact ⟨2,by decide,hb.2.1⟩
 · exact ⟨0,by decide,hb.2.2.2 x h⟩

-- Genuine source record and live row guarantee the newly exposed
-- source column succ i is actually blank, via literal PA induction.
include P in
theorem firstRecordGrowth3505(q b n T i E W F:A.α)(ans:Bool)(V:A.α→A.α→A.α)
 (hrec:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M E W F) (firstRecord ans))
 (hi:ltP A i T)
 (hg:GridMatches3452 A P q b n T i W (A.succ i) (V (num M 0))):
 GridMatches3452 A P q b n T i W (A.succ (A.succ i))
   (appendTape3476 A P (A.succ i) V (num M 0)):=by
 apply grownMatches3505 A P q b n T i W (A.succ i) V hg
 intro j hj
 obtain ⟨hhead,hcell⟩:=firstRecordBlankCell3511 A P q b n T E W F i (num M j) (A.succ i) ans hrec
   (lt_le A _ _ hi) (by rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))) ((succ_le_lt A C _ _).mpr hi) (lt_self_succ A C _)
 rcases hcell with ⟨_,h0,h1⟩|⟨he,_,_⟩|⟨he,_,_⟩
 · exact ⟨h0,h1,hhead⟩
 · have hh:=numInj2981 A P (show num M 0=num M 1 from he.trans (zero_add A C _).symm)
   omega
 · have hh:=numInj2981 A P (show num M 0=num M 2 from he)
   omega

#print axioms firstRecordGrowth3505
#print axioms grownMatches3505
#print axioms mixedScratchBounds3505
#print axioms patchScratchBounds3505
#print axioms scratchLegal3505
end ATG.PAResearch.A3505
