import ReadRows3484
import AppendGrid3476
namespace ATG.PAResearch.D3484
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- All real trits in the newly grown grid are legal, without assuming
-- external scratch contents at any internal address.
include P in
theorem grownLegal3484(q b n T i W cols:A.α)(V:A.α→A.α→A.α)
    (hg:GridMatches3452 A P q b n T i W cols (V (num M 0))):
    ∀p,∃w:Nat,w<3∧appendTape3476 A P cols V (num M 0) p=num M w:=by
  obtain ⟨hleft,hright,hold,hblank,htail,hbin,hquery⟩:=appendGridFields3476 A P q b n T i W cols V hg
  intro p
  rcases zero_or_pos A C p with rfl|hp
  · exact ⟨2,by decide,hleft⟩
  rcases trichotomy A C p (gridEnd3452 A P (A.succ cols)) with hp'|he|hp'
  · rcases hbin p hp hp' with h0|h1
    · exact ⟨0,by decide,h0⟩
    · exact ⟨1,by decide,h1⟩
  · rw [he];exact ⟨2,by decide,hright⟩
  · exact ⟨0,by decide,htail p hp'⟩

-- Same historical source head/selected read after the actual grow
-- step. Every preceding marker is zero, and its two data trits and
-- marker are preserved from the original physical five-work grid.
include P in
theorem grownSelected3484(q b n T i W cols:A.α)(V:A.α→A.α→A.α)(track:Nat)(hj:track<5)
    (hg:GridMatches3452 A P q b n T i W cols (V (num M 0)))
    (hshape:shapeI2997 M q b n T i W)(hi:ltP A i cols)(hcut:∀p,ltP A p cols→leP A p T):
    ∃ (col:A.α) (z:Nat),ltP A col cols∧z<3∧readI M q b n T i (num M track) (num M z) W∧
      (∀p,ltP A p col→appendTape3476 A P cols V (num M 0) (gridPos3452 A P p track 2)=A.zero)∧
      appendTape3476 A P cols V (num M 0) (gridPos3452 A P col track 2)=num M 1∧
      appendTape3476 A P cols V (num M 0) (gridPos3452 A P col track 0)=num M (z/2)∧
      appendTape3476 A P cols V (num M 0) (gridPos3452 A P col track 1)=num M (z%2):=by
  obtain ⟨col,hcol,hhead,hmark⟩:=gridSelectedHead3452 A P q b n T i W cols _ track hj hg hshape hi hcut
  have hM:V (num M 0) (gridPos3452 A P col track 2)=num M 1:=(hmark col hcol).mpr rfl
  obtain ⟨z,hz,hread,hhi,hlo⟩:=gridReadActual3452 A P q b n T i W cols col _ track hj hcol (hcut col hcol) hg hshape hM
  obtain ⟨hleft,hright,hold,hblank,htail,hbin,hquery⟩:=appendGridFields3476 A P q b n T i W cols V hg
  refine ⟨col,z,hcol,hz,hread,?_,?_,?_,?_⟩
  · intro p hp
    have hp':ltP A p cols:=lt_trans A C _ _ _ hp hcol
    have hne:p≠col:=fun he=>by rw [he] at hp;exact lt_irrefl A C _ hp
    have h0:V (num M 0) (gridPos3452 A P p track 2)=A.zero:=by
      rcases gridInteriorBinary3452 A P q b n T i W cols _ _ hg (gridPosBound3452 A P p cols track 2 hp' hj (by decide)).1 (gridPosBound3452 A P p cols track 2 hp' hj (by decide)).2 with h0|h1
      · exact h0
      · exact False.elim (hne ((hmark p hp').mp h1))
    rw [hold _ (gridPosBound3452 A P p cols track 2 hp' hj (by decide)).2];exact h0
  · rw [hold _ (gridPosBound3452 A P col cols track 2 hcol hj (by decide)).2];exact hM
  · rw [hold _ (gridPosBound3452 A P col cols track 0 hcol hj (by decide)).2];exact hhi
  · rw [hold _ (gridPosBound3452 A P col cols track 1 hcol hj (by decide)).2];exact hlo
#print axioms grownLegal3484
#print axioms grownSelected3484
end ATG.PAResearch.D3484
