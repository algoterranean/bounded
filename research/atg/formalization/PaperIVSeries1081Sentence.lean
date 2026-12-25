import PaperIVSeries1081CandidatePack
import PaperIVSeries1079CoordinateCut
import PaperIHorizonFinal1072

namespace ATG.PaperIVSeries1081.Literal
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.PaperIHorizonCut1072 ATG.PaperIHorizonCanonical1072 ATG.StandardV0 Filter
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1078 ATG.PaperIVSeries1080 ATG.PaperIVSeries1081
open ATG.PaperIVSeries1080.Candidate ATG.PaperIVSeries1081.Candidate
open PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 2500000

def candN {M : Model} (q n b : M.Num) : NEnv M :=
  fun i=>if i=0 then q else if i=1 then n else b
def candS {M : Model} (E W : M.Str) : SEnv M :=
  fun i=>if i=0 then W else E
def refN {M : Model} (n t b : M.Num) : NEnv M :=
  fun i=>if i=0 then n else if i=1 then t else b

/-- Closed literal totality sentence:
∃q∃E (valid dense code ∧ ∀n∃t∃b∃R∃W,
  checked actual reference and checked actual stationary run give same bit).
Its negation is the ordinary natural nonrepresentation statement with
the exact fully supplied unary-index certificate syntax. -/
def validBound : Formula :=
  subBound (fun _=>.var 0) (fun _=>0) validF

def candidateBound : Formula :=
  subBound (fun i=>.var (if i=0 then 3 else if i=1 then 2 else 0))
    (fun j=>if j=0 then 0 else 2) traceF

def refBound : Formula :=
  subBound (fun i=>.var (if i=0 then 2 else if i=1 then 1 else 0))
    (fun _=>1) referenceFormula

def totalSentence : FullFormula :=
  .someN <| .someS <| .and (.bounded validBound) <|
    .allN <| .someN <| .someN <| .someS <| .someS <|
      .and (.bounded refBound) (.bounded candidateBound)

theorem total_semantics (M : Model) (N : NEnv M) (S : SEnv M) :
    Holds M N S totalSentence ↔
      ∃ q : M.Num,∃ E : M.Str,
        Eval M (fun _=>q) (fun _=>E) validF ∧
        ∀ n : M.Num,∃ t b : M.Num,∃ R W : M.Str,
          Eval M (refN n t b) (fun _=>R) referenceFormula ∧
          Eval M (candN q n b) (candS E W) traceF := by
  simp only [totalSentence,Holds,validBound,refBound,candidateBound,eval_subBound]
  rfl

theorem listModel_std : listModel=stdModel := rfl

/-- Genuine standard canonical model refutes the closed totality
sentence, by arbitrary-code stationary soundness and reference soundness
for exactly the two literal supplied-record formulas. -/
theorem standard_not_total (N : NEnv stdCanonical) (S : SEnv stdCanonical) :
    ¬ Holds stdCanonical N S totalSentence := by
  intro h
  obtain ⟨q,E,hvalid,hall⟩ := (total_semantics _ _ _).mp h
  have hnever := executable_standard_no_rep (leftMatrix q E.val)
    (bulkMatrix q E.val) (rightMatrix q E.val)
  apply hnever
  intro n
  obtain ⟨t,b,R,W,hr,hc⟩ := hall n
  have hR : Eval listModel (ATG.PaperIVSeries1080.numEnv n t b) (fun _=>R.val) referenceFormula := by
    exact (std_absoluteness _ _ _).mp hr
  have hC : Eval listModel (ATG.PaperIVSeries1080.Candidate.numEnv q n b)
      (ATG.PaperIVSeries1080.Candidate.strEnv E.val W.val) traceF := by
    exact (std_absoluteness _ _ _).mp hc
  have hb := reference_literal_sound _ _ _ _ hR
  have hp := literal_candidate_sound _ _ _ _ _ hC
  rw [hp,hb]

def mkCW (f : Nat→List Bool) (hf : RN ultraBase (fun i=>(f i).length))
    (hc : ∀ i,Canon (f i)) : CWord ultraBase :=
  ⟨ofStrings f,(canonS_rep _).mpr (Filter.Eventually.of_forall hc),hf⟩

theorem marked_canon (r : List Bool) : Canon (PaperI.Native.mark r) :=
  Or.inr (by simp [PaperI.Native.mark])

theorem mk_num_rep (a : Num ultraBase) : mkNum (nr a) (nr_ret a)=a :=
  Subtype.ext (nr_exact a)

/-- Coordinate evaluation of an actual bounded formula on constructed
retained number/string sequences. This is the existing bounded
absoluteness plus elementary coordinate transfer, not an assumed
interpretation of the new checker. -/
theorem eval_mk_coord (p : Formula)
    (nf : Nat→Nat→Nat) (sf : Nat→Nat→List Bool)
    (hn : ∀ j,RN ultraBase (nf j))
    (hs : ∀ j,RN ultraBase (fun i=>(sf j i).length))
    (hc : ∀ j i,Canon (sf j i)) :
    Eval (canonical ultraBase) (fun j=>mkNum (nf j) (hn j))
      (fun j=>mkCW (sf j) (hs j) (hc j)) p ↔
    ∀ᶠ i in (U:Filter Nat),Eval listModel (fun j=>nf j i) (fun j=>sf j i) p := by
  rw [(embed ultraBase).bounded_absoluteness]
  change Eval ambient (Nrep nf) (Srep sf) p ↔ _
  rw [bounded_los]
  rfl

/-- Actual retained sizes of the literal nonstandard candidate code,
reference word, and complete stationary chronological word. -/
theorem code_length_eq (p q : Nat) :
    (cycleCode p q).length=q+q*q+q+1 := by
  unfold cycleCode packedCode PaperI.Native.mark
  rw [List.length_append,List.length_ofFn]
  rfl

theorem code_retained :
    RN ultraBase (fun i=>(cycleCode (ultraNum i) (ultraDen i)).length) := by
  have hq : RN ultraBase ultraDen := rn_base ultraBase
  have h := rn_add (rn_add (rn_add hq (rn_mul hq hq)) hq) (rn_const ultraBase 1)
  exact rn_mono h (Filter.Eventually.of_forall fun i=>le_of_eq (code_length_eq _ _))

theorem refB_retained (n : Nat→Nat) (hn : RN ultraBase n) :
    RN ultraBase (fun i=>B (n i)) := by
  have hn1 := rn_add hn (rn_const ultraBase 1)
  have hp := rn_add (rn_mul (rn_const ultraBase 4) (rn_pow hn1 2)) (rn_const ultraBase 10)
  exact rn_add (rn_mul (rn_mul (rn_const ultraBase 2) hn1) hp) (rn_const ultraBase 1)

theorem ref_retained (n : Nat→Nat) (hn : RN ultraBase n) :
    RN ultraBase (fun i=>(packRef (n i) (firstPass (n i))).length) := by
  have hB := refB_retained n hn
  have hr := rn_add (rn_mul (rn_mul (rn_add hn (rn_const ultraBase 3)) (rn_add hB (rn_const ultraBase 5)))
      (rn_add hB (rn_const ultraBase 1))) (rn_const ultraBase 1)
  exact rn_mono hr (Filter.Eventually.of_forall fun i=>reference_packed_length _)

theorem cand_retained (n : Nat→Nat) (hn : RN ultraBase n) :
    RN ultraBase (fun i=>(packTrace (ultraDen i) (n i) (cycleCode (ultraNum i) (ultraDen i))).length) := by
  have hq : RN ultraBase ultraDen := rn_base ultraBase
  have hq1:=rn_add hq (rn_const ultraBase 1)
  have hn1:=rn_add hn (rn_const ultraBase 1)
  have hlen:=rn_add (rn_add (rn_add (rn_mul hn1 hq) (rn_mul (rn_mul hn hq) hq1)) hq1)
      (rn_const ultraBase 1)
  exact rn_mono hlen (Filter.Eventually.of_forall fun i=>le_of_eq (trace_length _ _ _))

theorem cycle_canon (p q : Nat) : Canon (cycleCode p q) := by
  unfold cycleCode packedCode
  exact marked_canon _
theorem reference_canon (n t : Nat) : Canon (packRef n t) := by
  unfold packRef
  exact marked_canon _
theorem chronology_canon (q n : Nat) (E : List Bool) : Canon (packTrace q n E) := by
  unfold packTrace
  exact marked_canon _

def Q : Num ultraBase := mkNum ultraDen (rn_base ultraBase)
def Ecode : CWord ultraBase := mkCW (fun i=>cycleCode (ultraNum i) (ultraDen i))
  code_retained (fun i=>cycle_canon _ _)

theorem code_valid_cut :
    Eval (canonical ultraBase) (fun _=>Q) (fun _=>Ecode) validF := by
  apply (eval_mk_coord validF (fun _=>ultraDen) (fun _ i=>cycleCode (ultraNum i) (ultraDen i))
    (fun _=>rn_base ultraBase) (fun _=>code_retained) (fun _ _=>cycle_canon _ _)).mpr
  exact Filter.Eventually.of_forall fun i=>
    (valid_exact (ultraDen i) (ultraDen i) (ultraDen i) (cycleCode (ultraNum i) (ultraDen i)) (cycleCode (ultraNum i) (ultraDen i))).mpr
      (cycleCode_valid _ _ (ultra_den_pos i))

end
end ATG.PaperIVSeries1081.Literal
