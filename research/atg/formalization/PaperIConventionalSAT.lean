import PaperIConventionalDecoder
import PaperIConventionalTranslate
import PNP.Intuitionistic.CNFSAT

/-! All standard binary frozen parser inputs, including malformed words:
their exact SAT truth equals existence of a native satisfying assignment
to the computed same-index encoding. No polynomial-time machine
realization of the decoder, or native-to-single-tape simulation, is used. -/
namespace PaperI.ConventionalDecode
open PNP.Strings PNP.Problems
open PNP.Intuitionistic PNP.Intuitionistic.SATArithmetic
open ATG.PaperII PaperI.Native
set_option maxHeartbeats 600000

theorem clause_eval_exact (c : C) (a : Word) (σ : PNP.Problems.CNF.Assignment)
    (hc:c.Bounded a.length) (hσ:∀ j<a.length, a[j]?=some (σ j)) :
    (convertClause c).any (litTrue a)=c.eval σ := by
  induction c with
  | nil=>rfl
  | cons l c ih=>
    have hb:=clause_cons_bound.mp hc
    simp only [convertClause,List.map_cons,List.any_cons,PNP.Problems.CNF.Clause.eval]
    change (litTrue a (convertLiteral l) || (convertClause c).any (litTrue a))=_
    rw [ih hb.2]
    simp only [litTrue,convertLiteral,PNP.Problems.CNF.Literal.eval,hσ l.index hb.1]
    cases l.positive <;> cases σ l.index <;> rfl

theorem formula_eval_exact (f : F) (a : Word) (σ : PNP.Problems.CNF.Assignment)
    (hf:f.Bounded a.length) (hσ:∀ j<a.length, a[j]?=some (σ j)) :
    (convertFormula f).all (fun c=>c.any (litTrue a))=f.eval σ := by
  induction f with
  | nil=>rfl
  | cons c f ih=>
    have hb:=formula_cons_bound.mp hf
    simp only [convertFormula,List.map_cons,List.all_cons,PNP.Problems.CNF.Formula.eval]
    change ((convertClause c).any (litTrue a) && (convertFormula f).all (fun c=>c.any (litTrue a)))=_
    rw [clause_eval_exact c a σ hb.1 hσ,ih hb.2]

theorem native_sat_exact (f : F) :
    PNP.Problems.CNF.Satisfiable f ↔
      ∃ a:Word, RawParser.verify (encodeCNF (convertFormula f)) (mark a)=true := by
  constructor
  · rintro ⟨σ,hσ⟩
    let a:Word := (List.range f.variables).map σ
    have hl:a.length=f.variables := by simp [a]
    have he:∀ j<a.length,a[j]?=some (σ j) := by
      intro j hj
      have hj':j<f.variables:=by omega
      simp [a,hj']
    refine ⟨a,(RawParser.verify_iff _ _).mpr ⟨a,rfl,convertFormula f,rfl,?_⟩⟩
    unfold semanticVerify
    simp only [width_exact,hl,beq_self_eq_true,Bool.true_and]
    exact (formula_eval_exact f a σ (by rw [hl];exact f.bounded_variables) he).trans hσ
  · rintro ⟨a,ha⟩
    obtain ⟨bits,hb,g,hg,hv⟩:=(RawParser.verify_iff _ _).mp ha
    have he:bits=a := List.append_cancel_right (bs:=[true]) (by simpa only [mark] using hb)
    subst bits
    have hgf:g=convertFormula f:=RawParser.formula_encoding_injective hg
    subst g
    have hw:a.length=f.variables := by
      have hh:=(Bool.and_eq_true_iff.mp hv).1
      simpa [width_exact] using hh
    let σ:PNP.Problems.CNF.Assignment:=fun j=>a.getD j false
    have hσ:∀ j<a.length,a[j]?=some (σ j) := by
      intro j hj
      simp [σ,List.getD_eq_getElem?_getD,hj]
    exact ⟨σ,(formula_eval_exact f a σ (by rw [hw];exact f.bounded_variables) hσ).symm.trans (Bool.and_eq_true_iff.mp hv).2⟩

theorem decoded_sat_of_source (w : BitString) (h:SATLanguage (WordCode.code w)) :
    ∃ g,decode w=some g ∧ PNP.Problems.CNF.Satisfiable g := by
  change (sat (.var 2)).truth (fun v=>if v=2 then WordCode.code w else 0) at h
  rw [sat_truth] at h
  change ∃ a,verify (WordCode.code w) a=true at h
  obtain ⟨a,ha⟩:=h
  obtain ⟨hapos,halen⟩:=verify_bounds ha
  have hw := Nat.lt_of_lt_of_le (lt_two_pow_bitLength a) (Nat.pow_le_pow_right (by decide) halen)
  rw [SATChecker.verify_eq (WordCode.positive w) hapos hw,WordCode.word_code] at ha
  obtain ⟨g,hg,_,he⟩:=decode_complete _ _ _ 0 [] [] (by simp [PNP.Problems.CNF.Clause.Bounded])
    (by simp [PNP.Problems.CNF.Formula.Bounded]) ha
  exact ⟨g,(decode_exact _ _).mpr hg,_,he⟩

theorem source_sat_of_decoded (w : BitString) (g : F) (h:decode w=some g)
    (hs:PNP.Problems.CNF.Satisfiable g) : SATLanguage (WordCode.code w) := by
  obtain ⟨σ,hσ⟩:=hs
  have hd:Decoded 0 [] [] w g:=(decode_exact _ _).mp h
  have he:=decode_actual_length hd
  simp [CNFEncoding.clauses,CNFEncoding.literals] at he
  have hg:=CNFEncoding.variables_length g
  simp [CNFEncoding.encode] at hg
  have hm:g.variables≤w.length:=by omega
  let a:=CNFSAT.assignmentCode g.variables σ
  have hl:bitLength a=g.variables+1:=CNFSAT.assignment_length _ _
  have hal:1≤a:=WordCode.positive _
  have hbound:a<2^bitLength (WordCode.code w):=Nat.lt_of_lt_of_le (lt_two_pow_bitLength a)
    (Nat.pow_le_pow_right (by decide) (by rw [hl,WordCode.length];omega))
  have hv:AssignmentWord.payloadLength a=g.variables:=by
    simp [AssignmentWord.payloadLength,hl]
  have hA:∀ j<g.variables,CNFEncoding.assignment g.variables a j=σ j :=
    CNFSAT.assignment_value _ _
  have hEval:g.eval (CNFEncoding.assignment g.variables a)=true:=
    (PNP.Problems.CNF.Formula.eval_congr g.bounded_variables hA).trans hσ
  have hp:=decode_sound hd g.bounded_variables hEval
  change (sat (.var 2)).truth (fun v=>if v=2 then WordCode.code w else 0)
  rw [sat_truth]
  refine ⟨a,?_⟩
  change verify (WordCode.code w) a=true
  rw [SATChecker.verify_eq (WordCode.positive w) hal hbound,WordCode.word_code,hv]
  exact hp

def translate (w : BitString) : Word :=
  match decode w with
  | none=>encodeCNF ([[]] : ATG.PaperII.CNF)
  | some f=>encodeCNF (convertFormula f)

theorem translate_sat_exact (w : BitString) :
    SATLanguage (WordCode.code w) ↔ ∃ a:Word,RawParser.verify (translate w) (mark a)=true := by
  constructor
  · intro h
    obtain ⟨g,hg,hs⟩:=decoded_sat_of_source w h
    simpa [translate,hg] using (native_sat_exact g).mp hs
  · intro h
    cases hd:decode w with
    | none=>
      obtain ⟨a,ha⟩:=h
      have hh:(RawParser.verify (encodeCNF ([[]] : ATG.PaperII.CNF)) (mark a))=true := by simpa [translate,hd] using ha
      obtain ⟨bits,_,g,hg,hv⟩:=(RawParser.verify_iff _ _).mp hh
      have he:g=([[]] : ATG.PaperII.CNF):=RawParser.formula_encoding_injective hg
      subst g
      rw [emptyClause_semantic_reject] at hv
      contradiction
    | some g=>
      exact source_sat_of_decoded w g hd ((native_sat_exact g).mpr (by simpa [translate,hd] using h))

theorem translate_size (w : BitString) : (translate w).length≤3*w.length+7 := by
  cases h:decode w with
  | none=>simp [translate,h,encodeCNF,encodeClause,tokenOpen,tokenClose]
  | some g=>
    have hh:=decode_native_size ((decode_exact _ _).mp h)
    simp only [translate,h]
    omega

#print axioms clause_eval_exact
#print axioms formula_eval_exact
#print axioms native_sat_exact
#print axioms decoded_sat_of_source
#print axioms source_sat_of_decoded
#print axioms translate_sat_exact
#print axioms translate_size
end PaperI.ConventionalDecode
