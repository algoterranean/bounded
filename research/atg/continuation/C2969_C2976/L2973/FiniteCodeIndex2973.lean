import EmbeddedCode2973
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.NativeDynamic2957
open PaperI.Native PaperI.NativeSATCode
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Every internally bounded finite code bit index is standard. This is
-- an actual PA argument, not an assumption about arbitrary nonstandard
-- carriers. In particular it applies to the finite native state6 table.
include P in
theorem finiteIndex2973(x:A.α)(n:Nat)(h:leP A x (num M n)):
    ∃i:Nat,i≤n∧x=num M i:=by
  induction n with
  | zero=>
    have he:x=A.zero:=le_antisymm A C _ _ h (zero_le A C _)
    exact ⟨0,by decide,he⟩
  | succ n ih=>
    rw [numSucc2973 A P] at h
    rcases (le_succ_cases A C _ _).mp h with hle|he
    · obtain ⟨i,hi,hx⟩:=ih hle
      exact ⟨i,by omega,hx⟩
    · exact ⟨n+1,by omega,he.trans (numSucc2973 A P n).symm⟩

include P in
theorem markedInternalIndex2973(raw:List Bool)(x:A.α)
    (hx:leP A x ((M).length (embedWord2973 A (raw++[true])))):
    ∃i:Nat,i≤raw.length+1∧x=num M i∧
      ((M).bit x (embedWord2973 A (raw++[true]))↔(raw++[true]).getD i false=true):=by
  rw [embedMarkedLength2973 A P] at hx
  obtain ⟨i,hi,he⟩:=finiteIndex2973 A P x _ hx
  exact ⟨i,hi,he,he.symm ▸ embedWordBit2973 A P _ i⟩

#print axioms finiteIndex2973
#print axioms markedInternalIndex2973
end ATG.PAResearch.L2781
