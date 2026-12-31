import FrozenFrame3460
namespace ATG.PAResearch.D3468
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229 ATG.PAResearch.L3245
open ATG.PAResearch.D3460 ATG.PAResearch.D3452
open ATG.PAResearch.A3377
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 4000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Head positions for any cursor step; the same work1 query head remains
-- offset into represented metadata. Work functions at baseline remain
-- arbitrary externally but induction uses actual PA literal bits only.
noncomputable def cursorHeads3468(h0 h1 j:A.α):A.α:=if j=A.zero then h0 else h1

include P in
theorem pairBitsSame3468(W p r v:A.α)(hp:pairAtI M W p v)(hr:pairAtI M W r v):
    ((M).bit p W↔(M).bit r W)∧((M).bit (sc M p) W↔(M).bit (sc M r) W):=by
  have hn:∀x y:Nat,x≠y→num M x≠num M y:=fun x y h he=>h (numInj2981 A P he)
  have ho:(M).one=num M 1:=(zero_add A C _).symm
  unfold pairAtI at hp hr
  rw [ho] at hp hr
  rcases hp with ⟨he,h0,h1⟩|⟨he,h0,h1⟩|⟨he,h0,h1⟩ <;>
  rcases hr with ⟨he',h0',h1'⟩|⟨he',h0',h1'⟩|⟨he',h0',h1'⟩
  all_goals first
    | exact ⟨by tauto,by tauto⟩
    | exact False.elim (hn 0 1 (by decide) (he.symm.trans he'))
    | exact False.elim (hn 0 2 (by decide) (he.symm.trans he'))
    | exact False.elim (hn 1 0 (by decide) (he.symm.trans he'))
    | exact False.elim (hn 1 2 (by decide) (he.symm.trans he'))
    | exact False.elim (hn 2 0 (by decide) (he.symm.trans he'))
    | exact False.elim (hn 2 1 (by decide) (he.symm.trans he'))

-- Read the actual old physical cell pairs at a genuine SFrame and
-- transfer them to current row via actual literal FrozenFrame.
include P in
theorem frozenToFrame3468(q b n T old row s0 ip0 s ip h0 h1 k W:A.α)
    (H:A.α→A.α)(V:A.α→A.α→A.α)
    (base:SFrame A P q b n T old s0 ip0 W H V)
    (h:FrozenFrame3460 A P q b n T old row s ip h0 h1 k W):
    SFrame A P q b n T row s ip W (cursorHeads3468 A h0 h1) V ∧
      (M).bit (sOutLen M q b n T row k) W:=by
  obtain ⟨h0b,h1b,hs,hi,hhead0,hhead1,ho,hcell⟩:=h
  refine ⟨⟨hs,hi,?_⟩,ho⟩
  intro j hj
  have hbase:=base.2.2 j hj
  rcases finiteTape A P j hj with rfl|rfl
  · refine ⟨by simpa [cursorHeads3468] using h0b,by simpa [cursorHeads3468] using hhead0,?_⟩
    intro p hp
    obtain ⟨hl,hh⟩:=(hcell p hp).1
    exact (pairTransport3245 A P W W _ _ (V A.zero p) hl hh).mp (hbase.2.2 p hp)
  · have hn:num M 1≠A.zero:=by intro he;have h':1=0:=numInj2981 A P he;omega
    refine ⟨by simpa [cursorHeads3468,hn] using h1b,by simpa [cursorHeads3468,hn] using hhead1,?_⟩
    intro p hp
    obtain ⟨hl,hh⟩:=(hcell p hp).2
    exact (pairTransport3245 A P W W _ _ (V (num M 1) p) hl hh).mp (hbase.2.2 p hp)

include P in
theorem frameToFrozen3468(q b n T old row s0 ip0 s ip h0 h1 k W:A.α)
    (H:A.α→A.α)(V:A.α→A.α→A.α)
    (base:SFrame A P q b n T old s0 ip0 W H V)
    (h:SFrame A P q b n T row s ip W (cursorHeads3468 A h0 h1) V)
    (ho:(M).bit (sOutLen M q b n T row k) W):
    FrozenFrame3460 A P q b n T old row s ip h0 h1 k W:=by
  have j0:ltP A A.zero (num M 2):=numeralLt A P 0 2 (by decide)
  have j1:ltP A (num M 1) (num M 2):=numeralLt A P 1 2 (by decide)
  have hn:num M 1≠A.zero:=by intro he;have h':1=0:=numInj2981 A P he;omega
  obtain ⟨hb0,hhead0,hcells0⟩:=h.2.2 A.zero j0
  obtain ⟨hb1,hhead1,hcells1⟩:=h.2.2 (num M 1) j1
  refine ⟨by simpa [cursorHeads3468] using hb0,by simpa [cursorHeads3468,hn] using hb1,
    h.1,h.2.1,by simpa [cursorHeads3468] using hhead0,by simpa [cursorHeads3468,hn] using hhead1,ho,?_⟩
  intro p hp
  exact ⟨pairBitsSame3468 A P W _ _ _ ((base.2.2 _ j0).2.2 p hp) (hcells0 p hp),
    pairBitsSame3468 A P W _ _ _ ((base.2.2 _ j1).2.2 p hp) (hcells1 p hp)⟩

#print axioms pairBitsSame3468
#print axioms frozenToFrame3468
#print axioms frameToFrozen3468
end ATG.PAResearch.D3468
