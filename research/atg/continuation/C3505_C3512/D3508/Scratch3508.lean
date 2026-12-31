import MovePaths3500
import WriteTrackPrefix3500
import WriteRewind3500
namespace ATG.PAResearch.D3508
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.D3492 ATG.PAResearch.D3500
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual physical scratch delimiter and binary interior conditions.
-- Neither selected source head positions nor original source field
-- equality are presumed by this generic layout invariant.
def ScratchBounds3508(cols:A.α)(V:A.α→A.α→A.α):Prop:=
  V (num M 0) A.zero=num M 2∧
  V (num M 0) (gridEnd3452 A P cols)=num M 2∧
  (∀p,ltP A A.zero p→ltP A p (gridEnd3452 A P cols)→V (num M 0) p=A.zero∨V (num M 0) p=num M 1)∧
  (∀p,ltP A (gridEnd3452 A P cols) p→V (num M 0) p=A.zero)

include P in
theorem scratchLegal3508(cols:A.α)(V:A.α→A.α→A.α)(h:ScratchBounds3508 A P cols V):
    ∀p,∃w:Nat,w<3∧V (num M 0) p=num M w:=by
  intro p
  rcases zero_or_pos A C p with rfl|hp
  · exact ⟨2,by decide,h.1⟩
  rcases trichotomy A C p (gridEnd3452 A P cols) with hp'|he|hp'
  · rcases h.2.2.1 p hp hp' with h0|h1
    · exact ⟨0,by decide,h0⟩
    · exact ⟨1,by decide,h1⟩
  · rw [he];exact ⟨2,by decide,h.2.1⟩
  · exact ⟨0,by decide,h.2.2.2 p hp'⟩

include P in
theorem scratchBinaryPatch3508(cols p:A.α)(wr:Nat)(V:A.α→A.α→A.α)
    (h:ScratchBounds3508 A P cols V)(hp:ltP A A.zero p)(hb:ltP A p (gridEnd3452 A P cols))(hw:wr<2):
    ScratchBounds3508 A P cols (patchScratch3468 A V p (num M wr)):=by
  have hn:A.zero≠p:=fun he=>by rw [←he] at hp;exact lt_irrefl A C _ hp
  have hn':gridEnd3452 A P cols≠p:=fun he=>by rw [he] at hb;exact lt_irrefl A C _ hb
  refine ⟨?_,?_,?_,?_⟩
  · simp [patchScratch3468,show num M 0=A.zero by rfl,hn];exact h.1
  · simp [patchScratch3468,show num M 0=A.zero by rfl,hn'];exact h.2.1
  · intro x hx hx'
    by_cases he:x=p
    · subst x
      simp only [patchScratch3468,show num M 0=A.zero by rfl,true_and,if_true]
      have hh:wr=0∨wr=1:=by omega
      rcases hh with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [patchScratch3468,show num M 0=A.zero by rfl,true_and,if_neg he]
      exact h.2.2.1 x hx hx'
  · intro x hx
    have he:x≠p:=fun hh=>by rw [hh] at hx;exact lt_irrefl A C _ (lt_trans A C _ _ _ hb hx)
    simp only [patchScratch3468,show num M 0=A.zero by rfl,true_and,if_neg he]
    exact h.2.2.2 x hx

open scoped Classical in
theorem patchAtSame3508(V:A.α→A.α→A.α)(p a b:A.α):
    patchScratch3468 A (patchScratch3468 A V p a) p b=patchScratch3468 A V p b:=by
  funext j x
  unfold patchScratch3468
  by_cases h:j=A.zero∧x=p <;> simp [h]

-- The complete mathematical track patch, using actual column/track
-- coordinates and exact source write trit. Marker clear then set also
-- covers stay/clamp (same coordinate overwritten twice).
noncomputable def trackPatch3508(V:A.α→A.α→A.α)(old new:A.α)(r wr:Nat):A.α→A.α→A.α:=
  patchScratch3468 A
    (patchScratch3468 A
      (patchScratch3468 A (patchScratch3468 A V (gridPos3452 A P old r 0) (num M (wr/2))) (gridPos3452 A P old r 1) (num M (wr%2)))
      (gridPos3452 A P old r 2) A.zero)
    (gridPos3452 A P new r 2) (num M 1)

include P in
theorem trackPatchBounds3508(cols old new:A.α)(r wr:Nat)(V:A.α→A.α→A.α)
    (h:ScratchBounds3508 A P cols V)(ho:ltP A old cols)(hn:ltP A new cols)(hr:r<5)(hw:wr<3):
    ScratchBounds3508 A P cols (trackPatch3508 A P V old new r wr):=by
  have h0:=gridPosBound3452 A P old cols r 0 ho hr (by decide)
  have h1:=gridPosBound3452 A P old cols r 1 ho hr (by decide)
  have h2:=gridPosBound3452 A P old cols r 2 ho hr (by decide)
  have h3:=gridPosBound3452 A P new cols r 2 hn hr (by decide)
  exact scratchBinaryPatch3508 A P cols _ 1 _ (scratchBinaryPatch3508 A P cols _ 0 _
    (scratchBinaryPatch3508 A P cols _ (wr%2) _
      (scratchBinaryPatch3508 A P cols _ (wr/2) _ h h0.1 h0.2 (by omega)) h1.1 h1.2 (by omega)) h2.1 h2.2 (by decide)) h3.1 h3.2 (by decide)

include P in
theorem patchReadOther3508(V:A.α→A.α→A.α)(p x val:A.α)(h:x≠p):
    patchScratch3468 A V p val (num M 0) x=V (num M 0) x:=by
  simp [patchScratch3468,show num M 0=A.zero by rfl,h]
include P in
theorem patchReadSame3508(V:A.α→A.α→A.α)(p val:A.α):
    patchScratch3468 A V p val (num M 0) p=val:=by
  simp [patchScratch3468,show num M 0=A.zero by rfl]

#print axioms scratchLegal3508
#print axioms scratchBinaryPatch3508
#print axioms patchAtSame3508
#print axioms trackPatchBounds3508
#print axioms patchReadOther3508
#print axioms patchReadSame3508
end ATG.PAResearch.D3508
