import PNP.TM.MarkedFieldOutput
import PNP.TM.FieldHoleShift

/-! Increment the first unary register of a fixed-depth bank. All following
registers, binary output, and exterior frames are preserved. The suffix depth
is compiled; every register value is stored and processed on tape. -/
namespace PNP.TM.UnaryBankIncrement

open PNP.Strings PNP.Complexity SegmentScan FramedOutput UnaryFieldOutput

set_option maxRecDepth 10000

def seek : TM 2 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 1,.mark,.right⟩
    | 1,.zero | 1,.one => ⟨.running 1,s,.right⟩
    | 1,.blank => ⟨.halted .accept,.blank,.stay⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

def finish : TM 3 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 1,.mark,.left⟩
    | 1,.blank => ⟨.running 2,.one,.left⟩
    | 2,.one => ⟨.running 2,.one,.left⟩
    | 2,.mark => ⟨.halted .accept,.mark,.stay⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

def machine (depth : Nat) := seq (FixedFrameScan.rightMachine (depth+2))
  (seq seek (seq (FieldHoleShift.machine (depth+2)) finish))
def following (fields : List Nat) (index : Nat) := MarkedFieldOutput.unary (fields++[index])
def shifted (fields : List Nat) (index : Nat) (word : BitString) :=
  (word.map bitToSymbol).reverse :: (following fields index).reverse

theorem holeWord_append (xs ys : List (List Symbol)) :
    FieldHoleShift.word (xs++ys)=FieldHoleShift.word xs++FieldHoleShift.word ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,FieldHoleShift.word,ih,List.append_assoc,List.cons_append]

theorem unary_reverse_word (fields : List Nat) :
    FieldHoleShift.word (MarkedFieldOutput.unary fields).reverse=
      (FixedFrameScan.word (MarkedFieldOutput.unary fields)).reverse := by
  induction fields with
  | nil => rfl
  | cons count fields ih =>
    simp only [MarkedFieldOutput.unary] at ih
    simp only [MarkedFieldOutput.unary,List.map_cons,List.reverse_cons,holeWord_append,ih,
      FieldHoleShift.word,FixedFrameScan.word,List.reverse_cons,List.reverse_append,List.reverse_replicate,
      List.append_assoc]

theorem shifted_frame (fields : List Nat) (index : Nat) (word : BitString) (left : List Symbol) :
    FieldHoleShift.word (shifted fields index word)++left=
      (word.map bitToSymbol).reverse++ .mark::MarkedFieldOutput.frame (following fields index) left := by
  simp only [shifted,FieldHoleShift.word,following,unary_reverse_word,MarkedFieldOutput.frame_word,
    List.append_assoc,List.cons_append]

theorem following_data (fields : List Nat) (index : Nat) (word : BitString) (capacity : Nat) (right : List Symbol) :
    MarkedFieldOutput.data (following fields index) (word.map bitToSymbol++List.replicate capacity .blank++right)=
      data fields index word capacity right := by
  unfold following
  rw [MarkedFieldOutput.unary_append,MarkedFieldOutput.data_append]
  exact MarkedFieldOutput.unary_data fields index word capacity right

theorem markedData_nil_append (fields : List (List Symbol)) (rest : List Symbol) :
    MarkedFieldOutput.data fields []++rest=MarkedFieldOutput.data fields rest := by
  induction fields with
  | nil => rfl
  | cons f fs ih => simp only [MarkedFieldOutput.data,List.append_assoc,List.cons_append,ih]

theorem shifted_reverse (fields : List Nat) (index : Nat) (word : BitString) :
    (FieldHoleShift.word (shifted fields index word)).reverse=.mark::data fields index word 0 [] := by
  have h := shifted_frame fields index word []
  rw [List.append_nil] at h
  rw [h,MarkedFieldOutput.frame_word,List.append_nil,List.reverse_append,List.reverse_cons,List.reverse_reverse]
  rw [MarkedFieldOutput.word_data]
  simp only [List.reverse_reverse,List.cons_append,markedData_nil_append]
  have hd := following_data fields index word 0 []
  simpa only [List.replicate_zero,List.append_nil] using congrArg (List.cons Symbol.mark) hd

theorem shifted_clean (fields : List Nat) (index : Nat) (word : BitString) :
    FixedFrameScan.Clean (shifted fields index word) := by
  intro f hf s hs
  rcases List.mem_cons.mp hf with he | hm
  · subst f
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    cases b <;> decide
  · exact MarkedFieldOutput.unary_clean (fields++[index]) f (List.mem_reverse.mp hm) s hs

theorem shifted_length (fields : List Nat) (index : Nat) (word : BitString) :
    (shifted fields index word).length=fields.length+2 := by
  simp only [shifted,following,List.length_cons,List.length_reverse,MarkedFieldOutput.unary_length,
    List.length_append,List.length_cons,List.length_nil]

theorem shifted_word_length (fields : List Nat) (index : Nat) (word : BitString) :
    (FieldHoleShift.word (shifted fields index word)).length=word.length+fields.sum+index+fields.length+2 := by
  have h := shifted_frame fields index word []
  rw [List.append_nil] at h
  rw [h,MarkedFieldOutput.frame_word,List.append_nil]
  simp only [List.length_append,List.length_reverse,List.length_cons,List.length_map,MarkedFieldOutput.word_length,
    following,MarkedFieldOutput.unary_volume,MarkedFieldOutput.unary_length,List.sum_append_nat,
    List.sum_cons,List.sum_nil,List.length_append,List.length_cons,List.length_nil]
  omega

theorem seek_run (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps seek ⟨.running seek.start,FramedSourceLoop.marked (word.map bitToSymbol++List.replicate (spare+1) .blank++right) left⟩
      (word.length+2)=⟨.halted .accept,fromRight ((word.map bitToSymbol).reverse++ .mark::left)
        (.blank::(List.replicate spare .blank++right))⟩ := by
  have h0 := step_right seek 0 .mark .mark (.running 1) left
    (word.map bitToSymbol++ .blank::(List.replicate spare .blank++right)) rfl
  have h1 := scan_bits_right seek 1 word (.mark::left) (.blank::(List.replicate spare .blank++right))
    (by intro b; cases b <;> rfl)
  have h2 : steps seek ⟨.running 1,fromRight ((word.map bitToSymbol).reverse++ .mark::left)
      (.blank::(List.replicate spare .blank++right))⟩ 1=
      ⟨.halted .accept,fromRight ((word.map bitToSymbol).reverse++ .mark::left) (.blank::(List.replicate spare .blank++right))⟩ := rfl
  simpa only [FramedSourceLoop.marked,List.replicate_succ,List.cons_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    using FramedOutput.chain (FramedOutput.chain (j := 1) h0 h1) h2

theorem finish_run (count : Nat) (rest left : List Symbol) :
    steps finish ⟨.running finish.start,fromRight (.blank::(List.replicate count .one++ .mark::left)) (.mark::rest)⟩
      (count+3)=⟨.halted .accept,FramedSourceLoop.marked (List.replicate (count+1) .one++ .mark::rest) left⟩ := by
  have h0 := step_left finish 0 .mark .mark (.running 1) (.blank::(List.replicate count .one++ .mark::left)) rest rfl
  have h1 := step_fromLeft finish 1 .blank .one (.running 2) (List.replicate count .one++ .mark::left) (.mark::rest) rfl
  have h2 := scan_left finish 2 id (List.replicate count .one) (.mark::left) (.one:: .mark::rest)
    (by intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id,List.reverse_replicate,List.length_replicate] at h2
  have h3 : steps finish ⟨.running 2,fromLeft (.mark::left) (List.replicate count .one++ .one:: .mark::rest)⟩ 1=
      ⟨.halted .accept,FramedSourceLoop.marked (List.replicate (count+1) .one++ .mark::rest) left⟩ := by
    simpa only [List.replicate_succ',List.append_assoc,List.cons_append,List.nil_append] using
      (show steps finish ⟨.running 2,fromLeft (.mark::left) (List.replicate count .one++ .one:: .mark::rest)⟩ 1=
        ⟨.halted .accept,FramedSourceLoop.marked (List.replicate count .one++ .one:: .mark::rest) left⟩ from rfl)
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using FramedOutput.chain (FramedOutput.chain (FramedOutput.chain (j := 1) (k := 1) h0 h1) h2) h3

def runtime (count : Nat) (fields : List Nat) (index written : Nat) :=
  2*count+4*fields.sum+4*index+4*written+4*fields.length+15

theorem run (count : Nat) (fields : List Nat) (index : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k≤runtime count fields index word.length ∧
      steps (machine fields.length) ⟨.running (machine fields.length).start,
        tape (count::fields) index word (spare+1) left right⟩ k=
        ⟨.halted .accept,tape ((count+1)::fields) index word spare left right⟩ := by
  let fs := MarkedFieldOutput.unary (count::(fields++[index]))
  let rest := word.map bitToSymbol++List.replicate (spare+1) .blank++right
  have h0 := MarkedFieldOutput.forward_run fs rest left (MarkedFieldOutput.unary_clean _)
  have hlen : fs.length=fields.length+2 := by
    simp only [fs,MarkedFieldOutput.unary_length,List.length_cons,List.length_append,List.length_cons,List.length_nil]
  rw [hlen] at h0
  have htape : MarkedFieldOutput.tape fs rest left=tape (count::fields) index word (spare+1) left right := by
    change FramedSourceLoop.marked (List.replicate count .one++ .mark::MarkedFieldOutput.data (following fields index) rest) left=_
    rw [following_data]; rfl
  rw [htape] at h0
  have h1 := seek_run word spare (MarkedFieldOutput.frame fs left) right
  have hleft : (word.map bitToSymbol).reverse++ .mark::MarkedFieldOutput.frame fs left=
      FieldHoleShift.word (shifted fields index word)++(List.replicate count .one++ .mark::left) := by
    rw [shifted_frame]
    simp only [fs,MarkedFieldOutput.unary,List.map_cons,MarkedFieldOutput.frame,List.reverse_replicate]
    rfl
  rw [hleft] at h1
  have h2 := FieldHoleShift.run (shifted fields index word) (List.replicate count .one++ .mark::left)
    (List.replicate spare .blank++right) (shifted_length fields index word) (shifted_clean fields index word)
  have hdata : data fields index word 0 []++(List.replicate spare .blank++right)=data fields index word spare right := by
    have go (xs : List Nat) : data xs index word 0 []++(List.replicate spare .blank++right)=data xs index word spare right := by
      induction xs with
      | nil => simp [data,RemoteAdd.suffix,List.append_assoc]
      | cons x xs ih => simp only [data,List.append_assoc,List.cons_append,ih]
    exact go fields
  rw [shifted_reverse,List.cons_append,hdata] at h2
  have h3 := finish_run count (data fields index word spare right) left
  obtain ⟨a,ha,hu⟩ := seq_bounded_runs (FieldHoleShift.machine (fields.length+2)) finish _ _ _
    (3*(FieldHoleShift.word (shifted fields index word)).length+1) (count+3) .accept h2 h3
  obtain ⟨b,hb,hv⟩ := seq_bounded_runs seek (seq (FieldHoleShift.machine (fields.length+2)) finish) _ _ _
    (word.length+2) a .accept h1 hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (FixedFrameScan.rightMachine (fields.length+2))
    (seq seek (seq (FieldHoleShift.machine (fields.length+2)) finish)) _ _ _
    (MarkedFieldOutput.volume fs+(fields.length+2)+1) b .accept h0 hv
  refine ⟨k,?_,hr⟩
  rw [shifted_word_length] at ha
  simp only [fs,MarkedFieldOutput.unary_volume,List.sum_cons,List.sum_append_nat,List.sum_cons,List.sum_nil] at hk
  simp only [runtime]; omega

def polynomial : Polynomial := [15,4]
theorem runtime_le (count : Nat) (fields : List Nat) (index written limit : Nat)
    (hn : count+fields.sum+fields.length+index+written≤limit) :
    runtime count fields index written≤polynomial.eval limit := by
  simp only [runtime,polynomial,Polynomial.eval]; omega

end PNP.TM.UnaryBankIncrement
