import PaperIVSeries1083ArenaReference

namespace ATG.PaperIVSeries1083
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1082 ATG.NonstandardArithmetic
open ATG.PaperIHorizonCut1072 ATG.CanonicalStrings Filter ATG.TwoSorted
open ATG.PaperIVSeries1080.Candidate ATG.PaperIVSeries1081.Literal PaperI.NativeFormula
noncomputable section

/-- Only ordinary local acceptance of the explicit packed reference record
remains. Its stage count, physical bit length, exact marker and cut
retention do not need to be assumed separately. -/
theorem ref_complete_of_arena (R:Formula)
 (h:∀ (X:List Bool)(l:Nat),X.length=l+1→bitAt X l→
   Eval listModel (refN (M:=listModel) l (checkerWitness (binPrefix X l)).length
     (checkerBit (binPrefix X l)))
     (refS2 (M:=listModel) X (packedReference l (binPrefix X l))) R):
 BinaryRefComplete R:=by
 intro X l hl hX
 refine ⟨fun i=>(checkerWitness (binPrefix (X i) (l i))).length,
    fun i=>packedReference (l i) (binPrefix (X i) (l i)),
    referenceStageCount_retained X l hl,packedReference_retained X l hl,
    fun i=>packedReference_canonical _ _,?_⟩
 exact hX.mono fun i hi=>h _ _ hi.1 hi.2

#print axioms ref_complete_of_arena
end
end ATG.PaperIVSeries1083
