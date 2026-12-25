import PaperIVSeries1084PackedHeader
import PaperIVSeries1084HeaderAdds
import PaperIVSeries1084StageArena
import PaperIVSeries1084ReferenceSound

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1081.Literal ATG.PaperIVSeries1082 ATG.PaperIVSeries1083
set_option maxHeartbeats 5000000

theorem literal_generated_reference_accepts (X:List Bool)(l:Nat)
    (hlen:X.length=l+1)(hmark:bitAt X l) :
    Eval listModel (refN (M:=listModel) l (checkerWitness (binPrefix X l)).length (checkerBit (binPrefix X l)))
      (refS2 (M:=listModel) X (packedReference l (binPrefix X l))) referenceFormula :=by
  let n:=binPrefix X l
  have hn:=binPrefix_bound X l
  apply packed_ref_header l X hlen hmark (generated_header_adds l n X hn)
  dsimp only
  intro i hi
  exact actual_stage_gateAccepted l n i hn hi
    (push i (numEnv l (checkerWitness n).length (checkerBit n)))
    (strEnv X (packedReference l n)) (kT (free 0)) (hT (free 0)) (free 1)
    (fun e=>.var (e-1)) 1 rfl rfl rfl rfl rfl

theorem literal_reference_complete : BinaryRefComplete referenceFormula :=
  ref_complete_of_arena referenceFormula literal_generated_reference_accepts

/-- Closed literal binary-index stationary-representation sentence.
Both the old-language reference and candidate computations use explicit marked
binary input, actual bounded arithmetic syntax, and packed certificates. -/
def binaryStationarySentence : FullFormula := totalBinarySentence referenceFormula

theorem binary_stationary_independence_TV0 :
    ¬Provable ATG.MonotoneTV0.TV0Axiom (.not binaryStationarySentence) ∧
    ¬Provable ATG.MonotoneTV0.TV0Axiom binaryStationarySentence :=
  binary_independence_TV0_of_reference referenceFormula literal_reference_sound literal_reference_complete

theorem binary_stationary_independence_V0 :
    ¬Provable V0.Axiom (.not binaryStationarySentence) ∧
    ¬Provable V0.Axiom binaryStationarySentence :=
  binary_independence_V0_of_reference referenceFormula literal_reference_sound literal_reference_complete

#print axioms literal_generated_reference_accepts
#print axioms literal_reference_complete
#print axioms binary_stationary_independence_TV0
#print axioms binary_stationary_independence_V0
end ATG.PaperIVSeries1084
