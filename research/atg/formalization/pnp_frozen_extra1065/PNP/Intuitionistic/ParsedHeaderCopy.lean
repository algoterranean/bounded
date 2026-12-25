import PNP.Intuitionistic.ParsedWorkspaceCleanup
import PNP.TM.MarkedFieldCopy

/-! Copy the two raw machine headers through a fixed bank of marked fields.
The source zero delimiters are temporarily marks and are restored exactly.
Both numeric copies are appended to the bank; the original master survives. -/
namespace PNP.Intuitionistic.SATArithmetic.ParsedHeaderCopy

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity PNP.TM.SegmentScan PNP.TM.FramedOutput
open MarkedFieldOutput

set_option maxHeartbeats 2000000

def header (states start : Nat) : BitString := PrefixCode.encodeNat states++PrefixCode.encodeNat start
def bank (states start : Nat) (middle : List (List Symbol)) : List (List Symbol) :=
  List.replicate states .one :: List.replicate start .one :: middle
def copied (states start : Nat) (middle : List (List Symbol)) : List (List Symbol) :=
  middle++[List.replicate states .one,List.replicate start .one]
def inputTape (states start : Nat) (middle : List (List Symbol)) (word : BitString)
    (capacity : Nat) (left right : List Symbol) : Tape :=
  fromRight (.mark::left) ((header states start).map bitToSymbol++data middle (RemoteAdd.suffix 0 word capacity right))

def splitHeaders : TM 2 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.one => ⟨.running 0,s,.right⟩
    | 0,.zero => ⟨.running 1,.mark,.right⟩
    | 1,.one => ⟨.running 1,s,.right⟩
    | 1,.zero => ⟨.halted .accept,.mark,.stay⟩
    | _,s => ⟨.halted .reject,s,.stay⟩

def prepare : TM 7 := seq splitHeaders (MarkedFieldOutput.backward 2)

theorem split_run (states start : Nat) (tail left : List Symbol) :
    steps splitHeaders ⟨.running splitHeaders.start,fromRight (.mark::left)
      ((header states start).map bitToSymbol++tail)⟩ (states+start+2) =
        ⟨.halted .accept,FramedSourceLoop.marked tail (frame (unary [states,start]) left)⟩ := by
  have h0 := scan_right splitHeaders 0 id (List.replicate states .one) (.mark::left)
    (.zero::(List.replicate start .one++ .zero::tail)) (by
      intro s h; obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; rfl)
  have h1 := step_right splitHeaders 0 .zero .mark (.running 1) (List.replicate states .one++ .mark::left)
    (List.replicate start .one++ .zero::tail) rfl
  have h2 := scan_right splitHeaders 1 id (List.replicate start .one)
    (.mark::(List.replicate states .one++ .mark::left)) (.zero::tail) (by
      intro s h; obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; rfl)
  simp only [List.length_replicate,List.map_id,List.reverse_replicate] at h0 h2
  have h3 : steps splitHeaders ⟨.running 1,fromRight
      (List.replicate start .one++ .mark::(List.replicate states .one++ .mark::left)) (.zero::tail)⟩ 1 =
        ⟨.halted .accept,FramedSourceLoop.marked tail (frame (unary [states,start]) left)⟩ := by
    simp only [unary,frame,List.map_cons,List.map_nil,List.reverse_replicate]
    rfl
  have ht := chain (chain (chain h0 (k:=1) h1) h2) h3
  have he : states+1+start+1=states+start+2 := by omega
  simpa only [he,header,PrefixCode.encodeNat,List.map_append,List.map_replicate,List.map_cons,List.map_nil,
    bitToSymbol,List.append_assoc,List.cons_append,List.nil_append] using ht

theorem prepare_run (states start : Nat) (middle : List (List Symbol)) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    ∃ k, k≤2*states+2*start+7 ∧
      steps prepare ⟨.running prepare.start,inputTape states start middle word capacity left right⟩ k =
        ⟨.halted .accept,tape (bank states start middle) (RemoteAdd.suffix 0 word capacity right) left⟩ := by
  let tail := data middle (RemoteAdd.suffix 0 word capacity right)
  have h0 := split_run states start tail left
  obtain ⟨b,hb,h1⟩ := MarkedFieldOutput.backward_run (unary [states,start]) tail left (unary_clean _)
  obtain ⟨k,hk,ht⟩ := seq_bounded_runs splitHeaders (MarkedFieldOutput.backward 2) _ _ _
    (states+start+2) b .accept h0 h1
  refine ⟨k,?_,?_⟩
  · simp only [unary_volume,unary_length,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at hb
    omega
  · simpa only [inputTape,tape,bank,unary,data,List.map_cons,List.map_nil,tail] using ht

def restore : TM 4 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 1,s,.right⟩
    | 1,.one => ⟨.running 1,s,.right⟩
    | 1,.mark => ⟨.running 2,.zero,.right⟩
    | 2,.one => ⟨.running 2,s,.right⟩
    | 2,.mark => ⟨.running 3,.zero,.left⟩
    | 3,.zero | 3,.one => ⟨.running 3,s,.left⟩
    | 3,.mark => ⟨.halted .accept,s,.right⟩
    | _,s => ⟨.halted .reject,s,.stay⟩

theorem restore_run (states start : Nat) (middle : List (List Symbol)) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps restore ⟨.running restore.start,tape (bank states start middle)
      (RemoteAdd.suffix 0 word capacity right) left⟩ (2*states+2*start+5) =
        ⟨.halted .accept,inputTape states start middle word capacity left right⟩ := by
  let tail := data middle (RemoteAdd.suffix 0 word capacity right)
  have h0 := step_right restore 0 .mark .mark (.running 1) left
    (List.replicate states .one++ .mark::(List.replicate start .one++ .mark::tail)) rfl
  have h1 := scan_right restore 1 id (List.replicate states .one) (.mark::left)
    (.mark::(List.replicate start .one++ .mark::tail)) (by
      intro s h; obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; rfl)
  have h2 := step_right restore 1 .mark .zero (.running 2) (List.replicate states .one++ .mark::left)
    (List.replicate start .one++ .mark::tail) rfl
  have h3 := scan_right restore 2 id (List.replicate start .one)
    (.zero::(List.replicate states .one++ .mark::left)) (.mark::tail) (by
      intro s h; obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; rfl)
  simp only [List.length_replicate,List.map_id,List.reverse_replicate] at h1 h3
  let front := List.replicate start Symbol.one++ .zero::List.replicate states .one
  have h4 := step_left restore 2 .mark .zero (.running 3) (front++ .mark::left) tail rfl
  have h5 := scan_left restore 3 id front (.mark::left) (.zero::tail) (by
    intro s h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; rfl
    · rcases List.mem_cons.mp h with rfl | h
      · rfl
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; rfl)
  simp only [List.map_id] at h5
  have h6 := step_right restore 3 .mark .mark (.halted .accept) left (front.reverse++ .zero::tail) rfl
  have h4' : steps restore ⟨.running 2,fromRight
      (List.replicate start .one++ .zero::(List.replicate states .one++ .mark::left)) (.mark::tail)⟩ 1 =
        ⟨.running 3,fromLeft (front++ .mark::left) (.zero::tail)⟩ := by
    simpa only [front,List.append_assoc,List.cons_append] using h4
  have ht := chain (chain (chain (chain (chain (chain (j:=1) h0 h1) (k:=1) h2) h3) h4') h5) (k:=1) h6
  have he : 1+states+1+start+1+front.length+1=2*states+2*start+5 := by
    simp only [front,List.length_append,List.length_cons,List.length_replicate]; omega
  simpa only [he,inputTape,tape,bank,data,FramedSourceLoop.marked,header,PrefixCode.encodeNat,
    front,List.map_append,List.map_replicate,List.map_cons,List.map_nil,bitToSymbol,List.reverse_append,
    List.reverse_cons,List.reverse_replicate,List.append_assoc,List.cons_append,List.nil_append,tail] using ht

def copyHeaders : TM 216 := seq (MarkedFieldCopy.append 0 9) (MarkedFieldCopy.append 1 9)
def machine : TM 227 := seq prepare (seq copyHeaders restore)
def copyRuntime (states start : Nat) (middle : List (List Symbol)) (written : Nat) : Nat :=
  MarkedFieldCopy.appendRuntime [] (List.replicate start .one::middle) states written+
  MarkedFieldCopy.appendRuntime [List.replicate states .one] (middle++[List.replicate states .one]) start written
def runtime (states start : Nat) (middle : List (List Symbol)) (written : Nat) : Nat :=
  copyRuntime states start middle written+4*states+4*start+12

theorem copy_run (states start : Nat) (middle : List (List Symbol)) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hlen : middle.length=8) (hc : FixedFrameScan.Clean middle) :
    ∃ k, k≤copyRuntime states start middle word.length ∧
      steps copyHeaders ⟨.running copyHeaders.start,tape (bank states start middle)
        (RemoteAdd.suffix 0 word (states+start+spare+3) right) left⟩ k =
          ⟨.halted .accept,tape (bank states start (copied states start middle))
            (RemoteAdd.suffix 0 word (spare+1) right) left⟩ := by
  have hn := unary_clean [states]
  have hs := unary_clean [start]
  have hcs : FixedFrameScan.Clean (List.replicate start .one::middle) :=
    clean_append hs hc
  have hcn : FixedFrameScan.Clean (middle++[List.replicate states .one]) := clean_append hc hn
  obtain ⟨a,ha,ht⟩ := MarkedFieldCopy.append_run [] (List.replicate start .one::middle) states word (start+spare+1)
    left right (unary_clean []) hcs
  obtain ⟨b,hb,hu⟩ := MarkedFieldCopy.append_run [List.replicate states .one] (middle++[List.replicate states .one])
    start word spare left right hn hcn
  simp only [List.length_cons,List.length_nil] at ht hu
  rw [hlen] at ht
  rw [List.length_append,hlen] at hu
  have he : states+(start+spare+1)+2=states+start+spare+3 := by omega
  have he' : start+spare+1+1=start+spare+2 := by omega
  rw [he,he'] at ht
  simp only [List.nil_append,List.cons_append] at ht hu
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs (MarkedFieldCopy.append 0 9) (MarkedFieldCopy.append 1 9)
    _ _ _ a b .accept ht hu
  exact ⟨k,by unfold copyRuntime; omega,by
    simpa only [bank,copied,List.append_assoc,List.cons_append,List.nil_append] using hr⟩

theorem run (states start : Nat) (middle : List (List Symbol)) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hlen : middle.length=8) (hc : FixedFrameScan.Clean middle) :
    ∃ k, k≤runtime states start middle word.length ∧
      steps machine ⟨.running machine.start,inputTape states start middle word (states+start+spare+3) left right⟩ k =
        ⟨.halted .accept,inputTape states start (copied states start middle) word (spare+1) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := prepare_run states start middle word (states+start+spare+3) left right
  obtain ⟨b,hb,hu⟩ := copy_run states start middle word spare left right hlen hc
  have hv := restore_run states start (copied states start middle) word (spare+1) left right
  obtain ⟨bc,hbc,hw⟩ := seq_bounded_runs copyHeaders restore _ _ _ b (2*states+2*start+5) .accept hu hv
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs prepare (seq copyHeaders restore) _ _ _ a bc .accept ht hw
  exact ⟨k,by unfold runtime; omega,hr⟩

theorem data_blank_tail (middle : List (List Symbol)) (word : BitString) (capacity : Nat) :
    data middle (RemoteAdd.suffix 0 word capacity [])=
      data middle (RemoteAdd.suffix 0 word 0 [])++List.replicate capacity .blank := by
  induction middle with
  | nil => simp only [data,RemoteAdd.suffix,List.replicate_zero,List.nil_append,List.append_nil,
      List.cons_append]
  | cons f fs ih => simp only [data,ih,List.cons_append,List.append_assoc]

theorem input_blank_tail (states start : Nat) (middle : List (List Symbol)) (word : BitString)
    (capacity : Nat) (left : List Symbol) :
    TapeEquiv (inputTape states start middle word capacity left [])
      (inputTape states start middle word 0 left []) := by
  have h : TapeEquiv (FramedSourceLoop.marked
      ((header states start).map bitToSymbol++data middle (RemoteAdd.suffix 0 word capacity [])) left)
    (FramedSourceLoop.marked
      ((header states start).map bitToSymbol++data middle (RemoteAdd.suffix 0 word 0 [])) left) := by
    refine ⟨rfl,ListEquiv.refl _,?_⟩
    exact append_equiv _ (by rw [data_blank_tail]; exact trailing_blanks_equiv _ _)
  exact moveRight_TapeEquiv h

theorem run_blank_tail (states start : Nat) (middle : List (List Symbol)) (word : BitString)
    (left : List Symbol) (hlen : middle.length=8) (hc : FixedFrameScan.Clean middle) :
    ∃ k, k≤runtime states start middle word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape states start middle word 0 left []⟩ k =
        ⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (inputTape states start (copied states start middle) word 0 left []) := by
  obtain ⟨k,hk,ht⟩ := run states start middle word 0 left [] hlen hc
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv machine
    (input_blank_tail states start middle word (states+start+0+3) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (input_blank_tail states start (copied states start middle) word 1 left)⟩

def polynomial : Polynomial := Polynomial.add MarkedFieldCopy.appendPolynomial
  (Polynomial.add (Polynomial.compose MarkedFieldCopy.appendPolynomial [0,2]) [12,4])

theorem runtime_le (states start : Nat) (middle : List (List Symbol)) (written limit : Nat)
    (hn : states+start+volume middle+middle.length+written+1≤limit) :
    runtime states start middle written≤polynomial.eval limit := by
  have h0 := MarkedFieldCopy.appendRuntime_le [] (List.replicate start .one::middle) states written limit (by
    simp only [volume_cons,List.length_replicate,List.length_cons,List.length_nil]
    change 0+0+states+(start+volume middle)+(middle.length+1)+written≤limit
    omega)
  have h1 := MarkedFieldCopy.appendRuntime_le [List.replicate states .one] (middle++[List.replicate states .one])
    start written (2*limit) (by
      simp only [volume_append,volume_cons,List.length_replicate,List.length_append,List.length_cons,List.length_nil]
      change (states+0)+1+start+(volume middle+(states+0))+(middle.length+1)+written≤2*limit
      omega)
  simp only [runtime,copyRuntime,polynomial,Polynomial.eval_add,Polynomial.eval_compose,Polynomial.eval,
    Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_comm limit 2]
  omega

end PNP.Intuitionistic.SATArithmetic.ParsedHeaderCopy
