import PaperIPMMDecoderUpper
import PaperIPMMComponentSeparation

/-! Instantiate the real uniform incidence upper count with the completed
s-stage decoder. The only input still supplied is the lower fiber bound
from extracting/encoding actual U components of a canonical badness
witness. No hypothesis about how a circuit computes PMM is made here. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable {N k l J r s : Nat}

/-- Actual graph encodes a restriction if it is a genuine completion and
its free path subset admits the selected-term decoder certificate. -/
def Encodes (F : Family N k J) (s r : Nat) (G : Graph N k) (R : Restriction N k l) : Prop :=
  ∃ h : Compatible G R,Witnessed G F (fromRestriction G ⟨R,h⟩) s r

def decoderBound (N k l J r s : Nat) := (J*r)^s*(s*k+1)^(r*s)*(N-s).choose (l-s)

theorem encoded_count_upper (F : Family N k J) (bad : Restriction N k l→Prop) (G : Graph N k) :
    Fintype.card (EncOverG bad (Encodes F s r) G)≤decoderBound N k l J r s := by
  let f : EncOverG bad (Encodes F s r) G→WitnessedChoices G F l s r := fun R=>
    ⟨fromRestriction G ⟨R.val,Classical.choose R.property.2⟩,Classical.choose_spec R.property.2⟩
  have hf : Function.Injective f := by
    intro R U h
    apply Subtype.ext
    let A : CompatibleRestrictions G l:=⟨R.val,Classical.choose R.property.2⟩
    let B : CompatibleRestrictions G l:=⟨U.val,Classical.choose U.property.2⟩
    have he : (restrictionEquiv G l).symm A=(restrictionEquiv G l).symm B := congrArg Subtype.val h
    exact congrArg (fun X : CompatibleRestrictions G l=>X.val) ((restrictionEquiv G l).symm.injective he)
  exact (Fintype.card_le_of_injective f hf).trans (witnessed_choice_count G F)

/-- Exact cross-multiplied switching bad-event estimate given the one
remaining lower encoding fiber premise. The decoder bound D is now
instantiated, including all finite advice and the remaining free paths. -/
theorem decoded_bad_probability (F : Family N k J) (bad : Restriction N k l→Prop)
    (hlo : ∀ R : BadR bad,l.factorial^k≤2*l^(r*s)*Fintype.card (EncOverR bad (Encodes F s r) R)) :
    Fintype.card (BadR bad)*N.choose l≤Fintype.card (Restriction N k l)*(2*l^(r*s))*decoderBound N k l J r s :=
  encoding_double_count bad (Encodes F s r) _ _ hlo (encoded_count_upper F bad)

/-- The formula witness's width can be bounded without ordering or
renaming any selected term. T' is a subset of the union of s width-r
terms, so its cardinality is at most r*s. -/
def termUnion (C : Fin s→Term N k) : Finset (Edge N k) := Finset.univ.biUnion fun i=>(C i).toFinset

theorem termUnion_bound (C : Fin s→Term N k) (hw : ∀ i,(C i).length≤r) : (termUnion C).card≤r*s := by
  unfold termUnion
  have h1 := Finset.card_biUnion_le (s:=Finset.univ) (t:=fun i : Fin s=>(C i).toFinset)
  have h2 : (∑ i : Fin s,((C i).toFinset).card)≤∑ _i : Fin s,r := by
    apply Finset.sum_le_sum
    intro i hi
    exact (List.toFinset_card_le (C i)).trans (hw i)
  exact h1.trans (h2.trans (by simp [Nat.mul_comm]))

#print axioms encoded_count_upper
#print axioms decoded_bad_probability
#print axioms termUnion_bound
end
end PaperI.PMM
