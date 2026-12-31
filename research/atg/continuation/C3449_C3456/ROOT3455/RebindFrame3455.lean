import RebindQuery3455
namespace ATG.PAResearch.ROOT3455
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.A3377
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
local notation "C" => core_of_literal_PA A P
noncomputable def ReboundV(mx k F r j p:A.α):A.α:=
 if j=A.zero then A.zero else CountV A P mx k F A.zero r j p
def ReboundFrame(q b n T row s ip h mx k F r out W:A.α):Prop:=
 SFrame A P q b n T row s ip W (CountH A A.zero h) (ReboundV A P mx k F r)∧
 (M).bit (sOutLen M q b n T row out) W
include P in
theorem rebindClearCell3455(mx k F r a B U j p:A.α)
 (hj:ltP A j (num M 2))(hr:leP A r mx)
 (hOld:∀i,ltP A i k→((M).bit i U↔(M).bit i F))
 (hNew:∀i,ltP A i a→((M).bit (A.add k i) U↔(M).bit i B)):
 ClearV A P mx k F r a B j p=ReboundV A P mx (A.add k a) U r j p:=by
 rcases finiteTape A P j hj with rfl|rfl
 · simp [ClearV,ReboundV]
 · simpa [ClearV,ReboundV,nOneNe A P] using rebindAppend3455 A P mx k F A.zero r a B U p hr hOld hNew
include P in
theorem rebindClearFrame3455(q b n T row s ip h mx k F r a B U out W:A.α)
 (hr:leP A r mx)
 (hOld:∀i,ltP A i k→((M).bit i U↔(M).bit i F))
 (hNew:∀i,ltP A i a→((M).bit (A.add k i) U↔(M).bit i B)):
 ClearFrame A P q b n T row s ip h mx k F r a B out W↔
 ReboundFrame A P q b n T row s ip h mx (A.add k a) U r out W:=by
 unfold ClearFrame ReboundFrame SFrame
 constructor
 · rintro ⟨⟨hs,hi,hf⟩,ho⟩
   refine ⟨⟨hs,hi,?_⟩,ho⟩
   intro j hj
   obtain ⟨hh,ht,hcells⟩:=hf j hj
   refine ⟨hh,ht,?_⟩
   intro p hp
   rw [←rebindClearCell3455 A P _ _ _ _ _ _ _ _ _ hj hr hOld hNew]
   exact hcells p hp
 · rintro ⟨⟨hs,hi,hf⟩,ho⟩
   refine ⟨⟨hs,hi,?_⟩,ho⟩
   intro j hj
   obtain ⟨hh,ht,hcells⟩:=hf j hj
   refine ⟨hh,ht,?_⟩
   intro p hp
   rw [rebindClearCell3455 A P _ _ _ _ _ _ _ _ _ hj hr hOld hNew]
   exact hcells p hp
#print axioms rebindClearCell3455
#print axioms rebindClearFrame3455
end ATG.PAResearch.ROOT3455
