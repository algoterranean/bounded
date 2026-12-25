import PNP.Intuitionistic.OuterLiteralWriter
import PNP.Complexity.TableauStep

/-! Emit one unchanged-cell constraint from three on-tape variable indices.
The fixed 226-state writer restores the head/old/new indices and original
anchor, so an outer enumeration can reuse it at successive cells and symbols. -/
namespace PNP.Intuitionistic.SATArithmetic.FrameConstraintSource

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity PNP.Problems

def boundary : TM 18 := OneHotSourceWriter.through (pair false false)
def headWriter : TM 61 := seq (OuterLiteralWriter.machine true) boundary

def headBits (head : Nat) : BitString := CNFEncoding.literal ⟨head,true⟩ ++ [false,false]
def headRuntime (head before after written : Nat) : Nat :=
  OuterLiteralWriter.runtime head before after written + 6*head+2*before+4*after+4*written+32

theorem head_run (head before after : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ headRuntime head before after word.length ∧
      steps headWriter ⟨.running headWriter.start, RemoteAdd.inputTape head before after word (head+5+spare+1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape head before after (word ++ headBits head) (spare+1) left right⟩ := by
  let written := word ++ CNFEncoding.literal ⟨head,true⟩
  obtain ⟨a, ha, ht⟩ := pair_run false false after written (spare+1) (innerFrame before (innerFrame head left)) right
  obtain ⟨b, hb, hu⟩ := OneHotSourceWriter.through_run (pair false false) head before after written
    (written ++ [false,false]) (spare+1+2) (spare+1) left right a ht
  obtain ⟨c, hc, hv⟩ := OuterLiteralWriter.run true head before after word (spare+2) left right
  have hcap : spare+2+1 = spare+1+2 := by omega
  rw [hcap] at hv
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (OuterLiteralWriter.machine true) boundary _ _ _ c b .accept hv hu
  refine ⟨k, ?_, ?_⟩
  · simp only [written, List.length_append, CNFEncoding.literal_length] at ha
    simp only [headRuntime]
    omega
  · simpa only [written, headBits, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

def termTail (positive : Bool) : TM 32 := seq (LiteralWriter.machine positive) (pair false false)
def termBody (positive : Bool) : TM 61 := seq (RemoteLiteralWriter.machine positive) (termTail positive)
def termReturn (positive : Bool) : TM 65 := seq (termBody positive) (seq outward outward)
def termWriter (positive : Bool) : TM 67 := seq inward (termReturn positive)

def termBits (positive : Bool) (before after : Nat) : BitString :=
  CNFEncoding.literal ⟨before,positive⟩ ++ CNFEncoding.literal ⟨after,positive⟩ ++ [false,false]
def termRuntime (head before after written : Nat) : Nat :=
  RemoteLiteralWriter.runtime before after written + LiteralWriter.runtime after (written+before+3) +
    2*head+5*before+8*after+4*written+42

theorem term_run (positive : Bool) (head before after : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ termRuntime head before after word.length ∧
      steps (termWriter positive) ⟨.running (termWriter positive).start,
        RemoteAdd.inputTape head before after word (before+after+8+spare+1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape head before after (word ++ termBits positive before after) (spare+1) left right⟩ := by
  let first := word ++ CNFEncoding.literal ⟨before,positive⟩
  let both := first ++ CNFEncoding.literal ⟨after,positive⟩
  let output := both ++ [false,false]
  let frame := innerFrame head left
  let back := innerFrame before frame
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs outward outward _ _ _ (before+2) (head+2) .accept
    (outward_run before after output (spare+1) frame right)
    (RemoteAdd.outward_run head before after output (spare+1) left right)
  obtain ⟨b, hb, hu⟩ := pair_run false false after both (spare+1) back right
  obtain ⟨c, hc, hv⟩ := LiteralWriter.run positive after first (spare+1+2) back right
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs (LiteralWriter.machine positive) (pair false false) _ _ _ c b .accept hv hu
  obtain ⟨e, he, hx⟩ := RemoteLiteralWriter.run positive before after word (after+3+spare+2) frame right
  have hcap : after+3+spare+2+1 = after+3+(spare+1+2) := by omega
  rw [hcap] at hx
  obtain ⟨f, hf, hy⟩ := seq_bounded_runs (RemoteLiteralWriter.machine positive) (termTail positive) _ _ _ e d .accept hx hw
  obtain ⟨g, hg, hz⟩ := seq_bounded_runs (termBody positive) (seq outward outward) _ _ _ f a .accept hy ht
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs inward (termReturn positive) _ _ _ (head+2) g .accept
    (RemoteAdd.inward_run head before after word (before+3+(after+3+spare+2)+1) left right) hz
  refine ⟨k, ?_, ?_⟩
  · simp only [first, both, List.length_append, CNFEncoding.literal_length] at hb hc
    have hl : word.length+(before+3) = word.length+before+3 := by omega
    rw [hl] at hc
    simp only [termRuntime]
    omega
  · simpa only [output, both, first, termBits, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

def headPolynomial : Polynomial := Polynomial.add OuterLiteralWriter.polynomial [32,6]
def termPolynomial : Polynomial := Polynomial.add RemoteLiteralWriter.polynomial (Polynomial.add LiteralWriter.polynomial [42,8])

theorem headRuntime_le (head before after written n : Nat) (h : head+before+after+written ≤ n) :
    headRuntime head before after written ≤ headPolynomial.eval n := by
  have hl := OuterLiteralWriter.runtime_le head before after written n h
  simp only [headRuntime, headPolynomial, Polynomial.eval_add, Polynomial.eval]
  omega

theorem termRuntime_le (head before after written n : Nat) (h : head+before+after+written+3 ≤ n) :
    termRuntime head before after written ≤ termPolynomial.eval n := by
  have hb := RemoteLiteralWriter.runtime_le before after written n (by omega)
  have ha := LiteralWriter.runtime_le after (written+before+3) n (by omega)
  simp only [termRuntime, termPolynomial, Polynomial.eval_add, Polynomial.eval]
  omega

def footer : TM 18 := OneHotSourceWriter.through (pair true true)
def positiveEnd : TM 85 := seq (termWriter true) footer
def terms : TM 152 := seq (termWriter false) positiveEnd
def body : TM 213 := seq headWriter terms
def header : TM 13 := OneHotSourceWriter.through (FramedOutput.bit false)
def machine : TM 226 := seq header body

def bits (head before after : Nat) : BitString :=
  [false] ++ headBits head ++ termBits false before after ++ termBits true before after ++ [true,true]

theorem bits_length (head before after : Nat) : (bits head before after).length = head+2*before+2*after+24 := by
  simp only [bits, headBits, termBits, List.length_append, List.length_cons, List.length_nil, CNFEncoding.literal_length]
  omega

theorem source_eq (head before after : Nat) (rest : LocalConstraints.System) :
    bits head before after ++ SystemWriter.source rest = SystemWriter.source (TableauStep.frame head before after :: rest) := by
  simp only [bits, headBits, termBits, SystemWriter.source, TableauStep.frame, CNFEncoding.clauses,
    CNFEncoding.literals, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]

def measure (head before after written : Nat) : Nat := head+before+after+written+(bits head before after).length
def bodyPolynomial : Polynomial := Polynomial.add headPolynomial (Polynomial.add termPolynomial (Polynomial.add termPolynomial [33,6]))
def runtime (head before after written : Nat) : Nat := bodyPolynomial.eval (measure head before after written)

theorem run (head before after : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime head before after word.length ∧
      steps machine ⟨.running machine.start,
        RemoteAdd.inputTape head before after word ((bits head before after).length+spare+1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape head before after (word ++ bits head before after) (spare+1) left right⟩ := by
  let w1 := word ++ [false]
  let w2 := w1 ++ headBits head
  let w3 := w2 ++ termBits false before after
  let w4 := w3 ++ termBits true before after
  let rest := innerFrame before (innerFrame head left)
  obtain ⟨a, ha, ht⟩ := pair_run true true after w4 (spare+1) rest right
  obtain ⟨b, hb, hu⟩ := OneHotSourceWriter.through_run (pair true true) head before after w4 (w4 ++ [true,true])
    (spare+1+2) (spare+1) left right a ht
  obtain ⟨c, hc, hv⟩ := term_run true head before after w3 (spare+2) left right
  have hcap : spare+2+1 = spare+1+2 := by omega
  rw [hcap] at hv
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs (termWriter true) footer _ _ _ c b .accept hv hu
  obtain ⟨e, he, hx⟩ := term_run false head before after w2 (before+after+8+(spare+2)) left right
  obtain ⟨f, hf, hy⟩ := seq_bounded_runs (termWriter false) positiveEnd _ _ _ e d .accept hx hw
  obtain ⟨g, hg, hz⟩ := head_run head before after w1 (before+after+8+(before+after+8+(spare+2))) left right
  obtain ⟨j, hj, hjRun⟩ := seq_bounded_runs headWriter terms _ _ _ g f .accept hz hy
  obtain ⟨l, hl, hlRun⟩ := OneHotSourceWriter.through_run (FramedOutput.bit false) head before after word w1
    (head+5+(before+after+8+(before+after+8+(spare+2)))+1+1)
    (head+5+(before+after+8+(before+after+8+(spare+2)))+1) left right
    (2*after+2*word.length+5)
    (bit_run false after word (head+5+(before+after+8+(before+after+8+(spare+2)))+1) rest right)
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs header body _ _ _ l j .accept hlRun hjRun
  refine ⟨k, ?_, ?_⟩
  · let N := measure head before after word.length
    have hbits := bits_length head before after
    have hhead := headRuntime_le head before after w1.length N (by
      simp only [N, measure, w1, List.length_append, List.length_cons, List.length_nil]; omega)
    have hneg := termRuntime_le head before after w2.length N (by
      simp only [N, measure, w2, w1, headBits, List.length_append, List.length_cons, List.length_nil, CNFEncoding.literal_length]; omega)
    have hpos := termRuntime_le head before after w3.length N (by
      simp only [N, measure, w3, w2, w1, headBits, termBits, List.length_append,
        List.length_cons, List.length_nil, CNFEncoding.literal_length]; omega)
    have hw4 : head+before+after+w4.length ≤ N := by
      simp only [N, measure, w4, w3, w2, w1, headBits, termBits, List.length_append,
        List.length_cons, List.length_nil, CNFEncoding.literal_length]; omega
    have hN : head+before+after+word.length ≤ N := by simp only [N, measure]; omega
    change k ≤ bodyPolynomial.eval N
    simp only [bodyPolynomial, Polynomial.eval_add, Polynomial.eval]
    omega
  · have hsize : head+5+(before+after+8+(before+after+8+(spare+2)))+1+1 = (bits head before after).length+spare+1 := by
      rw [bits_length]; omega
    simpa only [hsize, w4, w3, w2, w1, bits, List.append_assoc] using hr

def dimensionPolynomial : Polynomial := [24,3]
def polynomial : Polynomial := Polynomial.compose bodyPolynomial dimensionPolynomial

theorem runtime_le (head before after written n : Nat) (h : head+before+after+written ≤ n) :
    runtime head before after written ≤ polynomial.eval n := by
  rw [polynomial, Polynomial.eval_compose]
  apply Polynomial.eval_mono
  simp only [measure, bits_length, dimensionPolynomial, Polynomial.eval]
  omega

theorem run_blank_tail (head before after : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime head before after word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start, RemoteAdd.inputTape head before after word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape head before after (word ++ bits head before after) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run head before after word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv machine
    (RemoteAdd.input_blank_tail _ _ _ _ ((bits head before after).length+0+1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ 1 _)⟩

end PNP.Intuitionistic.SATArithmetic.FrameConstraintSource
