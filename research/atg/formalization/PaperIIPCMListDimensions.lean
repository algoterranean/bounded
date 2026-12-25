import PaperIIPCMListCountFull
namespace ATG.PaperII.PCMListDimensions
open PaperI.Native PCMKernelClosure

/-- A supplied variable-width unary dimension is checked against the
actual complete ConePack decoder. Unlike a fixed-arity schema, both
list length and expected length are input data. The list grammar guard
prevents a malformed default empty list from passing at width zero. -/
def lengthCheck (w : Word) : Bool :=
  (ConePack.decode (right w)).isSome &&
    PCMListCountFull.listLength (right w)==List.replicate (left w).length true

theorem dimension_rep : BRep lengthCheck := by
  have hg:=PCMBooleanComp.boolComp _ right PCMListSemantics.listOK_rep PCMRight.right_rep
  have hc:=PCMWordCompFull.wordComp _ right PCMListCountFull.count_rep PCMRight.right_rep
  have hl:=PCMWordCompFull.wordComp _ left ProducerBasic.unary_rep PCMLeft.left_rep
  have he:=PCMPairFull.pair _ _ hc hl
  have hb:=PCMBooleanComp.boolComp _ _ PCMEquality.eq_rep he
  have hx:BRep (fun w=>PCMListCountFull.listLength (right w)==List.replicate (left w).length true):=by
    simpa [eqPair,left_pair,right_pair] using hb
  exact PCMConjunctionFull.conjunction _ _ hg hx

theorem dimension_exact (u w : Word) :
    lengthCheck (pairRaw u w)=true ↔ ∃ ls:List Word,ConePack.decode w=some ls ∧ ls.length=u.length := by
  unfold lengthCheck
  rw [left_pair,right_pair]
  cases he:ConePack.decode w with
  | none=>simp
  | some ls=>
    have hn:(PCMListCountFull.listLength w==List.replicate u.length true)=true ↔ ls.length=u.length:=by
      rw [PCMListCountFull.listLength,he]
      simp only [Option.getD_some,beq_iff_eq]
      constructor
      · intro e;exact (by simpa using congrArg List.length e)
      · intro e;rw [e]
    simp [hn]

theorem dimension_encoded (u : Word) (ls : List Word) :
    lengthCheck (pairRaw u (ConePack.encode ls))=true ↔ ls.length=u.length := by
  simp [dimension_exact,ConePack.decode_complete]

#print axioms dimension_rep
#print axioms dimension_exact
end ATG.PaperII.PCMListDimensions
