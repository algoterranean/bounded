import PNP.Intuitionistic.ParserBlocks

/-! Correctness and termination of the complete finite parser controller.
Every exit exposes a bounded unpinned cursor for the proved cleanup, and
acceptance is measured against the frozen bit-by-bit arithmetic parser. -/
namespace PNP.Intuitionistic.SATArithmetic.ParserController

open PNP.TM PNP.TM.Tape PNP.Strings

set_option maxRecDepth 5000

def Returned (a width bound : Nat) (whole : BitString) (output : Tape) : Prop :=
  ∃ before rest index seen, whole = before ++ rest ∧ index ≤ bound ∧
    seen ≤ AssignmentWord.payloadLength a ∧ TapeEquiv output (cursor a width before rest index seen)

theorem Returned.cursor (a width bound : Nat) (before rest : BitString) (index seen : Nat)
    (hj : index ≤ bound) (hs : seen ≤ AssignmentWord.payloadLength a) :
    Returned a width bound (before ++ rest) (ParserController.cursor a width before rest index seen) :=
  ⟨before, rest, index, seen, rfl, hj, hs, TapeEquiv.refl _⟩

theorem Returned.equiv {a width bound : Nat} {whole : BitString} {actual expected : Tape}
    (he : TapeEquiv actual expected) (hr : Returned a width bound whole expected) :
    Returned a width bound whole actual := by
  obtain ⟨before, rest, index, seen, hw, hj, hs, ht⟩ := hr
  exact ⟨before, rest, index, seen, hw, hj, hs, he.trans ht⟩

def RunsFrom (a width bound : Nat) (before source : BitString) (seen : Nat) (clause all openClause : Bool) : Prop :=
  ∃ t output, t ≤ budget source.length bound ∧
    steps machine ⟨.running (controlState 0 clause all openClause), cursor a width before source 0 seen⟩ t =
      ⟨.halted (if ParserSemantics.accepts (AssignmentWord.payloadLength a) a seen clause all openClause source
        then .accept else .reject), output⟩ ∧ Returned a width bound (before ++ source) output

private theorem chain {c d e : Config 3480} {i j : Nat}
    (h : steps machine c i = d) (g : steps machine d j = e) : steps machine c (i + j) = e := by
  rw [steps_add, h, g]

theorem literal_case (polarity clause all openClause : Bool) {a width bound : Nat} (hw : a < 2 ^ width)
    (before source : BitString) (seen : Nat) (hwidth : width ≤ bound)
    (hseen : seen ≤ AssignmentWord.payloadLength a) (hformula : before.length + 2 + source.length ≤ bound)
    (recurse : ∀ rest : BitString, rest.length < source.length + 2 → ∀ (pre : BitString) (s : Nat) (c : Bool),
      s ≤ AssignmentWord.payloadLength a → pre.length + rest.length ≤ bound → RunsFrom a width bound pre rest s c all true) :
    RunsFrom a width bound before (VerifierToken.tag polarity ++ source) seen clause all openClause := by
  have hl := bitLength_le_of_lt_pow hw
  have hm : AssignmentWord.payloadLength a ≤ bound := by unfold AssignmentWord.payloadLength; omega
  cases hp : PrefixCode.parseNat source with
  | none =>
      obtain ⟨t, ht, hr⟩ := missing_block polarity clause all openClause hw before source seen hp hwidth hformula
      refine ⟨t, cursor a width (before ++ VerifierToken.tag polarity ++ source) [] source.length seen,
        Nat.le_trans ht (unit_le_budget _ _), ?_, ?_⟩
      · simpa only [ParserSemantics.unterminated polarity _ _ _ _ _ _ _ hp, Bool.false_eq_true, ↓reduceIte] using hr
      · have hret := Returned.cursor a width bound (before ++ VerifierToken.tag polarity ++ source) [] source.length seen
          (by omega) hseen
        simpa only [List.append_nil, List.append_assoc] using hret
  | some value =>
      obtain ⟨index, rest⟩ := value
      have heq := PrefixCode.parseNat_reconstruct source index rest hp
      have hlen := congrArg List.length heq
      simp only [List.length_append, PrefixCode.encodeNat_length] at hlen
      let pre := before ++ VerifierToken.tag polarity ++ PrefixCode.encodeNat index
      have hwhole : before ++ (VerifierToken.tag polarity ++ source) = pre ++ rest := by
        dsimp only [pre]
        rw [List.append_assoc, List.append_assoc, heq]
      have hpre : pre.length + rest.length ≤ bound := by
        simp only [pre, List.length_append, tag_length, PrefixCode.encodeNat_length]; omega
      have hsem : ParserSemantics.accepts (AssignmentWord.payloadLength a) a seen clause all openClause
          (VerifierToken.tag polarity ++ source) =
          if index ≤ seen ∧ index < AssignmentWord.payloadLength a then
            ParserSemantics.accepts (AssignmentWord.payloadLength a) a (nextSeen index seen)
              (ParserSemantics.nextClauseFlag polarity clause (AssignmentWord.payloadLength a) a index) all true rest
          else false := by
        rw [← heq, ← List.append_assoc]
        exact ParserSemantics.literal polarity _ _ _ _ _ _ _ _
      obtain ⟨t, output, ht, hr, he⟩ := literal_block polarity clause all openClause hw before source rest index seen hp
        hwidth (by omega) hformula
      rw [literal_result] at hr
      by_cases hv : index ≤ seen ∧ index < AssignmentWord.payloadLength a
      · simp only [hv, literalReturn] at hr
        simp only [FirstOccurrenceParser.updated, hv] at he
        have hnext : nextSeen index seen ≤ AssignmentWord.payloadLength a := by
          simpa only [FirstOccurrenceParser.updated, hv, ↓reduceIte] using FirstOccurrenceParser.updated_le_length hseen index
        obtain ⟨j, final, hj, hs, hf⟩ := recurse rest (by omega) pre (nextSeen index seen)
          (ParserSemantics.nextClauseFlag polarity clause (AssignmentWord.payloadLength a) a index) hnext hpre
        obtain ⟨actual, ha, he'⟩ := ExhaustiveSearch.run_equiv machine he hs
        refine ⟨t + j, actual, ?_, ?_, ?_⟩
        · have hsmall : rest.length < (VerifierToken.tag polarity ++ source).length := by
            simp only [List.length_append, tag_length]; omega
          have hb := budget_step (bound := bound) hsmall
          omega
        · simpa only [hsem, hv, ↓reduceIte] using chain hr ha
        · rw [hwhole]
          exact Returned.equiv he' hf
      · simp only [hv, ↓reduceIte, literalReturn] at hr
        simp only [FirstOccurrenceParser.updated, hv, ↓reduceIte] at he
        refine ⟨t, output, Nat.le_trans ht (unit_le_budget _ _), ?_, ?_⟩
        · simpa only [hsem, hv, ↓reduceIte, Bool.false_eq_true] using hr
        · rw [hwhole]
          exact Returned.equiv he (Returned.cursor a width bound pre rest 0 seen (by omega) hseen)

theorem run {a width bound : Nat} (hw : a < 2 ^ width) (hwidth : width ≤ bound)
    (before source : BitString) (seen : Nat) (clause all openClause : Bool)
    (hseen : seen ≤ AssignmentWord.payloadLength a) (hformula : before.length + source.length ≤ bound) :
    RunsFrom a width bound before source seen clause all openClause := by
  generalize hsize : source.length = size
  induction size using Nat.strongRecOn generalizing before source seen clause all openClause with
  | ind size ih =>
      have hunit := unit_lower bound
      cases source with
      | nil =>
          refine ⟨1, cursor a width before [] 0 seen, ?_, ?_, Returned.cursor a width bound before [] 0 seen (by omega) hseen⟩
          · exact Nat.le_trans (by omega : 1 ≤ unit bound) (unit_le_budget 0 bound)
          · simpa only [ParserSemantics.empty, Bool.false_eq_true, ↓reduceIte] using
              end_run 0 (by decide) clause all openClause a width before 0 seen
      | cons first tail =>
          cases tail with
          | nil =>
              refine ⟨2, cursor a width (before ++ [first]) [] 0 seen, ?_, ?_, ?_⟩
              · have hb := unit_le_budget [first].length bound; omega
              · simpa only [ParserSemantics.single, Bool.false_eq_true, ↓reduceIte] using
                  single_run clause all openClause first a width before seen
              · simpa only [List.append_nil] using Returned.cursor a width bound (before ++ [first]) [] 0 seen (by omega) hseen
          | cons second rest =>
              have hrest : rest.length < size := by simp only [List.length_cons] at hsize; omega
              have htag : before.length + 2 + rest.length ≤ bound := by simp only [List.length_cons] at hformula; omega
              have hrec : ∀ tail : BitString, tail.length < rest.length + 2 → ∀ (pre : BitString) (s : Nat) (c : Bool),
                  s ≤ AssignmentWord.payloadLength a → pre.length + tail.length ≤ bound → RunsFrom a width bound pre tail s c all true := by
                intro tail ht pre s c hs hf
                apply ih tail.length (by simp only [List.length_cons] at hsize; omega) pre tail s c all true hs hf rfl
              cases first <;> cases second
              · obtain ⟨j, final, hj, hr, he⟩ := ih rest.length hrest (before ++ [false,false]) rest seen false (all && clause) false
                  hseen (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) rfl
                have htagrun := clause_tag clause all openClause a width before rest seen
                refine ⟨2 + j, final, ?_, ?_, ?_⟩
                · have hb := budget_step (bound := bound) (show rest.length < (false :: false :: rest).length by simp only [List.length_cons]; omega)
                  omega
                · simpa only [ParserSemantics.endClause] using chain htagrun hr
                · simpa only [List.append_assoc, List.cons_append, List.nil_append] using he
              · exact literal_case true clause all openClause hw before rest seen hwidth hseen htag hrec
              · exact literal_case false clause all openClause hw before rest seen hwidth hseen htag hrec
              · cases openClause
                · have h0 := finish_closed clause all a width before rest seen
                  have h1 := finished clause all a width (before ++ [true,true]) rest seen
                  refine ⟨3, cursor a width (before ++ [true,true]) rest 0 seen, ?_, ?_, ?_⟩
                  · have hb := unit_le_budget (true :: true :: rest).length bound; omega
                  · simpa only [ParserSemantics.finish, Bool.not_false, Bool.true_and] using chain h0 h1
                  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                      Returned.cursor a width bound (before ++ [true,true]) rest 0 seen (by omega) hseen
                · refine ⟨2, cursor a width (before ++ [true]) (true :: rest) 0 seen, ?_, ?_, ?_⟩
                  · have hb := unit_le_budget (true :: true :: rest).length bound; omega
                  · simpa only [ParserSemantics.finish, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using
                      finish_open clause all a width before rest seen
                  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                      Returned.cursor a width bound (before ++ [true]) (true :: rest) 0 seen (by omega) hseen

end PNP.Intuitionistic.SATArithmetic.ParserController
