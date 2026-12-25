import PNP.Intuitionistic.OneHotSourceWriter
import PNP.Intuitionistic.RemoteLiteralWriter

/-! Emit a literal whose index is the outer of three unary fields. All three
indices and the outer anchor are preserved. The fixed 43-state machine reads
its index from tape and crosses the middle register on every unary copy. -/
namespace PNP.Intuitionistic.SATArithmetic.OuterLiteralWriter

open PNP.Strings PNP.TM PNP.TM.Tape PNP.TM.FramedOutput PNP.TM.RemoteUnaryAppend PNP.Complexity

def through (M : TM n) : TM (2 + (n + 2)) := seq inward (seq M outward)

theorem through_run (M : TM n) (middle index : Nat) (word output : BitString)
    (capacity finalCapacity : Nat) (left right : List Symbol) (k : Nat)
    (h : steps M ⟨.running M.start, layout index word capacity (innerFrame middle left) right⟩ k =
      ⟨.halted .accept, layout index output finalCapacity (innerFrame middle left) right⟩) :
    ∃ j, j ≤ k + 2 * middle + 4 ∧
      steps (through M) ⟨.running (through M).start, FramedFor.inputTape middle index word capacity left right⟩ j =
        ⟨.halted .accept, FramedFor.inputTape middle index output finalCapacity left right⟩ := by
  obtain ⟨a, ha, ht⟩ := seq_bounded_runs M outward _ _ _ k (middle+2) .accept h
    (outward_run middle index output finalCapacity left right)
  obtain ⟨j, hj, hr⟩ := seq_bounded_runs inward (seq M outward) _ _ _ (middle+2) a .accept
    (inward_run middle index word capacity left right) ht
  exact ⟨j, by omega, hr⟩

def copyBody : TM 9 := through (FramedOutput.bit true)
def copy : TM 14 := FramedFor.controller copyBody

theorem copy_run (count middle index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ count * (2 * middle + 2 * index + 2 * word.length + 4 * count + 13) + 2 ∧
      steps copy ⟨.running copy.start, RemoteAdd.inputTape count middle index word (count + spare) left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape middle index (word ++ List.replicate count true) spare (innerFrame count left) right⟩ := by
  let data := fun j => RemoteAdd.suffix middle [] 0 (RemoteAdd.suffix index (word ++ List.replicate j true) (count-j+spare) right)
  let bound := 2 * middle + 2 * index + 2 * (word.length+count) + 9
  obtain ⟨k, hk, ht⟩ := FramedSourceLoop.run copyBody data count bound left (by
    intro j hj frame
    obtain ⟨a, ha, hr⟩ := through_run (FramedOutput.bit true) middle index (word ++ List.replicate j true)
      ((word ++ List.replicate j true) ++ [true]) (count-(j+1)+spare+1) (count-(j+1)+spare) frame right
      (2*index+2*(word ++ List.replicate j true).length+5)
      (bit_run true index (word ++ List.replicate j true) (count-(j+1)+spare) (innerFrame middle frame) right)
    refine ⟨a, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate] at ha
      dsimp [bound]
      omega
    · have he : count-(j+1)+spare+1 = count-j+spare := by omega
      simpa only [data, RemoteAdd.suffix, FramedSourceLoop.marked, FramedFor.inputTape,
        List.map_nil, List.replicate_zero, List.nil_append, he, List.replicate_succ', List.append_assoc] using hr)
  refine ⟨k, ?_, ?_⟩
  · have he : bound+2*count+4 = 2*middle+2*index+2*word.length+4*count+13 := by dsimp [bound]; omega
    rwa [he] at hk
  · simpa only [data, RemoteAdd.inputTape, RemoteAdd.suffix, FramedSourceLoop.inputTape,
      FramedSourceLoop.marked, FramedFor.inputTape, List.map_nil, List.replicate_zero, List.nil_append,
      List.append_nil, Nat.sub_zero, Nat.sub_self, Nat.zero_add] using ht

def header (positive : Bool) : TM 18 := OneHotSourceWriter.through (pair (!positive) positive)
def delimiter : TM 9 := through (FramedOutput.bit false)
def finish : TM 11 := seq delimiter outward
def writeIndex : TM 25 := seq copy finish
def machine (positive : Bool) : TM 43 := seq (header positive) writeIndex

def runtime (count middle index written : Nat) : Nat :=
  count * (2*middle+2*index+2*written+4*count+17) + 5*count+4*middle+6*index+6*written+37

theorem run (positive : Bool) (count middle index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime count middle index word.length ∧
      steps (machine positive) ⟨.running (machine positive).start,
        RemoteAdd.inputTape count middle index word (count+3+spare+1) left right⟩ k =
        ⟨.halted .accept, RemoteAdd.inputTape count middle index
          (word ++ CNFEncoding.literal ⟨count,positive⟩) (spare+1) left right⟩ := by
  let tagged := word ++ [!positive,positive]
  let copied := tagged ++ List.replicate count true
  let output := copied ++ [false]
  let frame := innerFrame count left
  obtain ⟨a, ha, ht⟩ := through_run (FramedOutput.bit false) middle index copied output
    (spare+2) (spare+1) frame right (2*index+2*copied.length+5)
    (bit_run false index copied (spare+1) (innerFrame middle frame) right)
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs delimiter outward _ _ _ a (count+2) .accept ht
    (RemoteAdd.outward_run count middle index output (spare+1) left right)
  obtain ⟨c, hc, hv⟩ := copy_run count middle index tagged (spare+2) left right
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs copy finish _ _ _ c b .accept hv hu
  obtain ⟨e, he, hx⟩ := pair_run (!positive) positive index word (count+(spare+2)) (innerFrame middle frame) right
  obtain ⟨f, hf, hy⟩ := OneHotSourceWriter.through_run (pair (!positive) positive) count middle index word tagged
    (count+(spare+2)+2) (count+(spare+2)) left right e hx
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs (header positive) writeIndex _ _ _ f d .accept hy hw
  refine ⟨k, ?_, ?_⟩
  · simp only [tagged, copied, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, Nat.zero_add] at ha hc
    have htime : count * (2*middle+2*index+2*(word.length+2)+4*count+13) =
        count * (2*middle+2*index+2*word.length+4*count+17) := by congr 1; omega
    rw [htime] at hc
    simp only [runtime]
    omega
  · have hcap : count+(spare+2)+2 = count+3+spare+1 := by omega
    have hout : output = word ++ CNFEncoding.literal ⟨count,positive⟩ := by
      cases positive <;> simp [output, copied, tagged, CNFEncoding.literal, VerifierToken.tag,
        PrefixCode.encodeNat, List.append_assoc]
    simpa only [hcap, hout] using hr

def polynomial : Polynomial := [37,23,4]

theorem runtime_le (count middle index written n : Nat) (h : count+middle+index+written ≤ n) :
    runtime count middle index written ≤ polynomial.eval n := by
  have hm := Nat.mul_le_mul (show count ≤ n by omega)
    (show 2*middle+2*index+2*written+4*count+17 ≤ 4*n+17 by omega)
  have he : n*(4*n+17) = 4*n*n+17*n := by simp [Nat.mul_add, Nat.mul_comm]
  rw [he] at hm
  have hp : polynomial.eval n = 4*n*n+23*n+37 := by
    simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
  rw [hp, runtime]
  omega

theorem run_blank_tail (positive : Bool) (count middle index : Nat) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime count middle index word.length ∧ ∃ actual,
      steps (machine positive) ⟨.running (machine positive).start, RemoteAdd.inputTape count middle index word 0 left []⟩ k =
        ⟨.halted .accept, actual⟩ ∧ TapeEquiv actual
        (RemoteAdd.inputTape count middle index (word ++ CNFEncoding.literal ⟨count,positive⟩) 0 left []) := by
  obtain ⟨k, hk, ht⟩ := run positive count middle index word 0 left []
  obtain ⟨actual, ha, he⟩ := run_of_tapeEquiv (machine positive)
    (RemoteAdd.input_blank_tail _ _ _ _ (count+3+0+1) left).symm ht
  exact ⟨k, hk, actual, ha, he.trans (RemoteAdd.input_blank_tail _ _ _ _ 1 _)⟩

end PNP.Intuitionistic.SATArithmetic.OuterLiteralWriter
