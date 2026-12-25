import PaperIVSeries1082BinaryInput
import PaperIVSeries1082BinaryPack

namespace ATG.PaperIVSeries1082
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1078 ATG.PaperIVSeries1079
open ATG.PaperIVSeries1080.Candidate ATG.PaperIVSeries1081.Candidate ATG.PaperIVSeries1081.Literal
open ATG.TwoSorted ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.PaperIHorizonCut1072 ATG.PaperIHorizonCanonical1072 ATG.StandardV0 Filter
open PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 3000000

def xSeq (X : Nat→List Bool) (l : Nat→Nat) := fun i=>binPrefix (X i) (l i)
def binaryWSeq (X : Nat→List Bool) (l : Nat→Nat) :=
  fun i=>binPack (ultraDen i) (l i) (cycleCode (ultraNum i) (ultraDen i)) (X i)

theorem binary_candidate_retained (X : Nat→List Bool) (l : Nat→Nat) (hl:RN ultraBase l) :
    RN ultraBase (fun i=>(binaryWSeq X l i).length) := by
  have hq := rn_base ultraBase
  have h3 := rn_const ultraBase 3
  have h1 := rn_const ultraBase 1
  have h := rn_add (rn_mul (rn_add (rn_mul h3 hl) h3) (rn_mul (rn_mul hq hq) (rn_add hq h1))) h1
  exact rn_mono h (Filter.Eventually.of_forall fun i=>le_of_eq (binPack_length _ _ _ _))

theorem binary_candidate_canon (q l : Nat) (E X : List Bool) : Canon (binPack q l E X) := by
  unfold binPack
  exact marked_canon _

theorem binary_prefix_records_agree (X : Nat→List Bool) (l : Nat→Nat) (hl:RN ultraBase l) :
    ∀ᶠ i in (U:Filter Nat),
      stationary (leftMatrix (ultraDen i) (cycleCode (ultraNum i) (ultraDen i)))
        (bulkMatrix (ultraDen i) (cycleCode (ultraNum i) (ultraDen i)))
        (rightMatrix (ultraDen i) (cycleCode (ultraNum i) (ultraDen i))) (xSeq X l i)=
      (checkerBit (xSeq X l i):F₂) := by
  obtain ⟨k,hk⟩ := (rn_iff ultraBase _).mp hl
  exact (hk.and (eventually_above k)).mono fun i hi=>by
    have hbound : xSeq X l i≤2^(ultraDen i^k) :=
      (Nat.le_of_lt (binPrefix_bound (X i) (l i))).trans (Nat.pow_le_pow_right (by decide) hi.1)
    have hh := checker_binary_horizon i k (Nat.le_of_lt hi.2) (xSeq X l i) hbound
    have hd := cycleCode_decode (ultraNum i) (ultraDen i) (ultra_den_pos i) (num_lt_den i).le
    rw [hd.1,hd.2.1,hd.2.2,rational_cycle_exact _ _ _ (ultra_den_pos i),hh]

/-- Actual old-language candidate evaluation, with binary input strings
and complete packed matrix power records, in a genuine canonical TV0 cut.
No retained unary representative of the represented magnitude is used. -/
theorem binary_candidate_cut_coords (X : Nat→List Bool) (l : Nat→Nat)
    (hl:RN ultraBase l) (hX:RN ultraBase (fun i=>(X i).length))
    (hc:∀ i,Canon (X i)) (hvalid:∀ᶠ i in (U:Filter Nat),(X i).length=l i+1 ∧ bitAt (X i) (l i)) :
    Eval (canonical ultraBase)
      (fun j=>if j=0 then Q else if j=1 then mkNum l hl else Bnum (xSeq X l))
      (fun j=>if j=0 then mkCW (binaryWSeq X l) (binary_candidate_retained X l hl) (fun i=>binary_candidate_canon _ _ _ _)
        else if j=1 then Ecode else mkCW X hX hc) binTraceF := by
  let nf : Nat→Nat→Nat :=fun j=>if j=0 then ultraDen else if j=1 then l else bSeq (xSeq X l)
  let sf : Nat→Nat→List Bool :=fun j=>if j=0 then binaryWSeq X l else if j=1 then fun i=>cycleCode (ultraNum i) (ultraDen i) else X
  have hn : ∀ j,RN ultraBase (nf j) := by
    intro j;unfold nf
    split
    · exact rn_base ultraBase
    · split
      · exact hl
      · exact b_retained _
  have hs : ∀ j,RN ultraBase (fun i=>(sf j i).length) := by
    intro j;unfold sf
    split
    · exact binary_candidate_retained X l hl
    · split
      · exact code_retained
      · exact hX
  have hcan : ∀ j i,Canon (sf j i) := by
    intro j i;unfold sf
    split
    · exact binary_candidate_canon _ _ _ _
    · split
      · exact cycle_canon _ _
      · exact hc i
  have hall : ∀ᶠ i in (U:Filter Nat),Eval listModel (fun j=>nf j i) (fun j=>sf j i) binTraceF :=
    ((binary_prefix_records_agree X l hl).and hvalid).mono fun i hi=>by
      exact literal_binary_pack_complete _ _ _ _ _ (cycleCode_valid _ _ (ultra_den_pos i))
        hi.2.1 hi.2.2 (checker_bit_bound _) hi.1
  have hr := (eval_mk_coord binTraceF nf sf hn hs hcan).mpr hall
  have heN : (fun j=>mkNum (nf j) (hn j)) =
      (fun j=>if j=0 then Q else if j=1 then mkNum l hl else Bnum (xSeq X l)) := by
    funext j
    by_cases h0:j=0
    · subst j;rfl
    · by_cases h1:j=1
      · subst j;rfl
      · simp only [nf,h0,h1,if_false];rfl
  have heS : (fun j=>mkCW (sf j) (hs j) (hcan j)) =
      (fun j=>if j=0 then mkCW (binaryWSeq X l) (binary_candidate_retained X l hl) (fun i=>binary_candidate_canon _ _ _ _)
        else if j=1 then Ecode else mkCW X hX hc) := by
    funext j
    by_cases h0:j=0
    · subst j;rfl
    · by_cases h1:j=1
      · subst j;rfl
      · simp only [sf,h0,h1,if_false]
  rw [heN,heS] at hr
  exact hr

/-- No standard finite dense code can be accompanied for every binary
input by an actual locally checked stationary record with target bit.
This is direct natural binary quantification, separate from the still
unserialized reference-checker full literal sentence. -/
theorem standard_binary_no_rep (q : Nat) (E : List Bool) :
    ¬∀ l X, X.length=l+1 → bitAt X l →
      ∃ W, Eval listModel (numEnv q l (checkerBit (binPrefix X l))) (binStrEnv E X W) binTraceF := by
  intro h
  apply executable_standard_no_rep (leftMatrix q E) (bulkMatrix q E) (rightMatrix q E)
  intro n
  obtain ⟨l,X,hl,hm,hd⟩:=every_index_binary n
  obtain ⟨W,hw⟩:=h l X hl hm
  have hs := literal_binary_candidate_sound _ _ _ _ _ _ hw
  rw [hd] at hs
  exact hs

end
end ATG.PaperIVSeries1082
