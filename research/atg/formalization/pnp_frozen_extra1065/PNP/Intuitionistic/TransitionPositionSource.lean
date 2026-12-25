import PNP.TM.UnaryDirectionMove
import PNP.TM.TransitionMetadata
import PNP.Intuitionistic.TransitionIndexSource

/-! Compute transition positions from decoded metadata and retained tableau
counters. Ten input fields survive; next-head and right-room fields are
appended by an actual fixed 420-state machine. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionPositionSource

open PNP.Strings PNP.TM PNP.TM.Tape PNP.Complexity UnaryFieldOutput

structure Registers where
  old : Nat
  next : Nat
  states : Nat
  width : Nat
  head : Nat
  oldState : Nat
  readSymbol : Nat
  nextState : Nat
  writeSymbol : Nat
  direction : Fin 3

def before (r : Registers) : List Nat :=
  [r.old,r.next,r.states,r.width,r.head,r.oldState,r.readSymbol,r.nextState,r.writeSymbol]
def fields (r : Registers) : List Nat := before r ++ [r.direction.val]
def nextHead (r : Registers) : Nat := UnaryDirectionMove.position r.head r.direction
def rightRoom (r : Registers) : Nat := r.width-(r.head+1)
def headFields (r : Registers) : List Nat := fields r ++ [nextHead r]
def outputFields (r : Registers) : List Nat := fields r ++ [nextHead r,rightRoom r]

def loadHead := UnaryFieldArithmetic.access 10 ⟨4,by decide⟩
def moveHead := through UnaryDirectionMove.machine 9
def saveHead := UnaryFieldArithmetic.save 10
def loadWidth := UnaryFieldArithmetic.access 11 ⟨3,by decide⟩
def subtractHead := UnaryFieldSubtract.access 11 ⟨4,by decide⟩
def predRoom := UnaryFieldSubtract.pred 11
def saveRoom := UnaryFieldArithmetic.save 11
def machine : TM 420 := seq loadHead (seq moveHead (seq saveHead
  (seq loadWidth (seq subtractHead (seq predRoom saveRoom)))))

def space (r : Registers) : Nat := r.head+r.width+3
def capacity (r : Registers) (spare : Nat) : Nat := r.head+r.width+spare+2-nextHead r-rightRoom r
def runtime (r : Registers) (written : Nat) : Nat :=
  UnaryFieldArithmetic.accessRuntime (fields r) 4 0 written+
  UnaryDirectionMove.throughRuntime (before r) r.head written r.direction+
  UnaryFieldArithmetic.saveRuntime (fields r) (nextHead r) written+
  UnaryFieldArithmetic.accessRuntime (headFields r) 3 0 written+
  UnaryFieldSubtract.accessRuntime (headFields r) 4 r.width written+
  UnaryFieldSubtract.predRuntime (headFields r) (r.width-r.head) written+
  UnaryFieldArithmetic.saveRuntime (headFields r) (rightRoom r) written

private theorem add_capacity (values : List Nat) (source : Fin n) (index : Nat) (word : BitString)
    (cap : Nat) (left right : List Symbol) (hlen : values.length=n)
    (h : UnaryFieldArithmetic.lookup values source.val+1 ≤ cap) :
    ∃ k, k ≤ UnaryFieldArithmetic.accessRuntime values source.val index word.length ∧
      steps (UnaryFieldArithmetic.access n source)
        ⟨.running (UnaryFieldArithmetic.access n source).start,tape values index word cap left right⟩ k =
        ⟨.halted .accept,tape values (index+UnaryFieldArithmetic.lookup values source.val) word
          (cap-UnaryFieldArithmetic.lookup values source.val) left right⟩ := by
  have he : UnaryFieldArithmetic.lookup values source.val+(cap-UnaryFieldArithmetic.lookup values source.val-1)+1=cap := by omega
  have hf : cap-UnaryFieldArithmetic.lookup values source.val-1+1 = cap-UnaryFieldArithmetic.lookup values source.val := by omega
  simpa only [he,hf] using UnaryFieldArithmetic.access_run values source index word
    (cap-UnaryFieldArithmetic.lookup values source.val-1) left right hlen

private theorem save_capacity (values : List Nat) (index : Nat) (word : BitString)
    (cap : Nat) (left right : List Symbol) (h : 2 ≤ cap) :
    ∃ k, k ≤ UnaryFieldArithmetic.saveRuntime values index word.length ∧
      steps (UnaryFieldArithmetic.save values.length)
        ⟨.running (UnaryFieldArithmetic.save values.length).start,tape values index word cap left right⟩ k =
        ⟨.halted .accept,tape (values ++ [index]) 0 word (cap-1) left right⟩ := by
  have he : cap-2+2=cap := by omega
  have hf : cap-2+1=cap-1 := by omega
  simpa only [he,hf] using UnaryFieldArithmetic.save_run values index word (cap-2) left right

theorem nextHead_le (r : Registers) : nextHead r ≤ r.head+1 := by
  dsimp [nextHead,UnaryDirectionMove.position]
  split <;> first | omega | (split <;> omega)

theorem run (r : Registers) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime r word.length ∧
      steps machine ⟨.running machine.start,tape (fields r) 0 word (space r+spare+1) left right⟩ k =
        ⟨.halted .accept,tape (outputFields r) 0 word (capacity r spare) left right⟩ := by
  let c0 := space r+spare+1
  let c1 := c0-r.head
  let c2 := c1+r.head-nextHead r
  let c3 := c2-1
  let c4 := c3-r.width
  let c5 := c4+min r.width r.head
  let c6 := c5+min (r.width-r.head) 1
  have hn := nextHead_le r
  have h0 : r.head+1 ≤ c0 := by dsimp [c0,space]; omega
  have h1 : 2 ≤ c1 := by dsimp [c1,c0,space]; omega
  have h2 : 2 ≤ c2 := by dsimp [c2,c1,c0,space]; omega
  have h3 : r.width+1 ≤ c3 := by dsimp [c3,c2,c1,c0,space]; omega
  have h4 : 1 ≤ c4 := by dsimp [c4]; omega
  have h5 : 1 ≤ c5 := by dsimp [c5]; omega
  have h6 : 2 ≤ c6 := by dsimp [c6,c5,c4,c3,c2,c1,c0,space]; omega
  have hroom : r.width-r.head-1 = rightRoom r := by dsimp [rightRoom]; omega
  have hcap : c6-1 = capacity r spare := by
    dsimp [c6,c5,c4,c3,c2,c1,c0,space,capacity,rightRoom]
    omega
  have hhead : UnaryFieldArithmetic.lookup (fields r) 4 = r.head := rfl
  have hwidth : UnaryFieldArithmetic.lookup (headFields r) 3 = r.width := rfl
  have hhead' : UnaryFieldArithmetic.lookup (headFields r) 4 = r.head := rfl
  obtain ⟨a,ha,hta⟩ := add_capacity (fields r) ⟨4,by decide⟩ 0 word c0 left right (show (fields r).length=10 from rfl) (by simpa only [hhead] using h0)
  simp only [hhead,Nat.zero_add] at hta
  obtain ⟨b,hb,htb⟩ := UnaryDirectionMove.through_run (before r) r.head r.direction word (c1-2) left right
  have he1 : c1-2+2=c1 := by omega
  simp only [he1] at htb
  obtain ⟨c,hc,htc⟩ := save_capacity (fields r) (nextHead r) word c2 left right h2
  obtain ⟨d,hd,htd⟩ := add_capacity (headFields r) ⟨3,by decide⟩ 0 word c3 left right (show (headFields r).length=11 from rfl) (by simpa only [hwidth] using h3)
  simp only [hwidth,Nat.zero_add] at htd
  obtain ⟨e,he,hte⟩ := UnaryFieldSubtract.access_run (headFields r) ⟨4,by decide⟩ r.width word (c4-1) left right
    (show (headFields r).length=11 from rfl)
  have he4 : c4-1+1=c4 := by omega
  have he5 : c4-1+min r.width r.head+1=c5 := by dsimp [c5]; omega
  simp only [hhead',he4,he5] at hte
  obtain ⟨f,hf,htf⟩ := UnaryFieldSubtract.pred_run (headFields r) (r.width-r.head) word (c5-1) left right
  have he6 : c5-1+1=c5 := by omega
  have he7 : c5-1+min (r.width-r.head) 1+1=c6 := by dsimp [c6]; omega
  simp only [he6,he7,hroom] at htf
  obtain ⟨g,hg,htg⟩ := save_capacity (headFields r) (rightRoom r) word c6 left right h6
  change a ≤ UnaryFieldArithmetic.accessRuntime (fields r) 4 0 word.length at ha
  change d ≤ UnaryFieldArithmetic.accessRuntime (headFields r) 3 0 word.length at hd
  change e ≤ UnaryFieldSubtract.accessRuntime (headFields r) 4 r.width word.length at he
  obtain ⟨fg,hfg,htfg⟩ := seq_bounded_runs predRoom saveRoom _ _ _ f g .accept htf htg
  obtain ⟨efg,hefg,htefg⟩ := seq_bounded_runs subtractHead (seq predRoom saveRoom) _ _ _ e fg .accept hte htfg
  obtain ⟨defg,hdefg,htdefg⟩ := seq_bounded_runs loadWidth (seq subtractHead (seq predRoom saveRoom)) _ _ _ d efg .accept htd htefg
  obtain ⟨cdefg,hcdefg,htcdefg⟩ := seq_bounded_runs saveHead (seq loadWidth (seq subtractHead (seq predRoom saveRoom))) _ _ _ c defg .accept htc htdefg
  obtain ⟨bcdefg,hbcdefg,htbcdefg⟩ := seq_bounded_runs moveHead (seq saveHead (seq loadWidth (seq subtractHead (seq predRoom saveRoom)))) _ _ _ b cdefg .accept htb htcdefg
  obtain ⟨k,hk,ht⟩ := seq_bounded_runs loadHead (seq moveHead (seq saveHead (seq loadWidth (seq subtractHead (seq predRoom saveRoom))))) _ _ _ a bcdefg .accept hta htbcdefg
  exact ⟨k,by simp only [runtime]; omega,by
    simpa only [hcap,headFields,outputFields,List.append_assoc,List.singleton_append] using ht⟩

def polynomial : Polynomial := Polynomial.compose [54,67,12] [2,3]
def spacePolynomial : Polynomial := [3,1]

theorem bounds (r : Registers) (written limit : Nat)
    (h : (fields r).sum+10+written ≤ limit) :
    runtime r written ≤ polynomial.eval limit ∧ space r ≤ spacePolynomial.eval limit := by
  have hn := nextHead_le r
  have hr : rightRoom r ≤ r.width := by dsimp [rightRoom]; omega
  have hv : r.head+r.width ≤ (fields r).sum := by
    simp only [fields,before,List.sum_append_nat,List.sum_cons,List.sum_nil]; omega
  have hl : (fields r).length=10 := rfl
  have hhl : (headFields r).length=11 := rfl
  have hhs : (headFields r).sum=(fields r).sum+nextHead r := by simp [headFields,List.sum_append_nat]
  have hbs : (fields r).sum=(before r).sum+r.direction.val := by simp [fields,List.sum_append_nat]
  have hbl : (before r).length=9 := rfl
  let m := 3*limit+2
  have h0 : (fields r).sum+(fields r).length+0+written ≤ m := by dsimp [m]; omega
  have h1 : (before r).sum+(before r).length+r.direction.val+r.head+written ≤ m := by dsimp [m]; omega
  have h2 : (fields r).sum+(fields r).length+nextHead r+written ≤ m := by dsimp [m]; omega
  have h3 : (headFields r).sum+(headFields r).length+0+written ≤ m := by dsimp [m]; omega
  have h4 : (headFields r).sum+(headFields r).length+r.width+written ≤ m := by dsimp [m]; omega
  have h5 : (headFields r).sum+(headFields r).length+(r.width-r.head)+written ≤ m := by omega
  have h6 : (headFields r).sum+(headFields r).length+rightRoom r+written ≤ m := by omega
  have ha := UnaryFieldArithmetic.accessRuntime_le (fields r) 4 0 written m (by rw [hl]; decide) h0
  have hb := UnaryDirectionMove.runtime_le (before r) r.head written m r.direction h1
  have hc := UnaryFieldArithmetic.saveRuntime_le (fields r) (nextHead r) written m h2
  have hd := UnaryFieldArithmetic.accessRuntime_le (headFields r) 3 0 written m (by rw [hhl]; decide) h3
  have he := UnaryFieldSubtract.accessRuntime_le (headFields r) 4 r.width written m (by rw [hhl]; decide) h4
  have hf : UnaryFieldSubtract.predRuntime (headFields r) (r.width-r.head) written ≤ Polynomial.eval [9,4] m := by
    simp only [UnaryFieldSubtract.predRuntime,Polynomial.eval]; omega
  have hg := UnaryFieldArithmetic.saveRuntime_le (headFields r) (rightRoom r) written m h6
  have hp : runtime r written ≤ Polynomial.eval [54,67,12] m := by
    simp only [runtime,UnaryFieldArithmetic.polynomial,UnaryDirectionMove.polynomial,
      UnaryFieldSubtract.polynomial,UnaryFieldArithmetic.savePolynomial,Polynomial.eval,
      Nat.mul_zero,Nat.add_zero,Nat.mul_add,← Nat.mul_assoc] at *
    omega
  constructor
  · have hm : Polynomial.eval [2,3] limit=m := by simp [m,Polynomial.eval,Nat.mul_comm,Nat.add_comm]
    simpa only [polynomial,Polynomial.eval_compose,hm] using hp
  · simp only [space,spacePolynomial,Polynomial.eval]; omega

theorem capacity_conservation (r : Registers) (spare : Nat) :
    capacity r spare+(nextHead r+rightRoom r+2) = space r+spare+1 := by
  have hn := nextHead_le r
  have hr : rightRoom r ≤ r.width := by dsimp [rightRoom]; omega
  dsimp [capacity,space]
  omega

theorem capacity_positive (r : Registers) (spare : Nat) : spare+1 ≤ capacity r spare := by
  have hn := nextHead_le r
  have hr : rightRoom r ≤ r.width := by dsimp [rightRoom]; omega
  dsimp [capacity]
  omega

theorem run_capacity (r : Registers) (word : BitString) (cap : Nat) (left right : List Symbol)
    (h : space r+1 ≤ cap) :
    ∃ k, k ≤ runtime r word.length ∧
      steps machine ⟨.running machine.start,tape (fields r) 0 word cap left right⟩ k =
        ⟨.halted .accept,tape (outputFields r) 0 word (cap-(nextHead r+rightRoom r+2)) left right⟩ := by
  have he : space r+(cap-space r-1)+1=cap := by omega
  have hh := capacity_conservation r (cap-space r-1)
  have hf : capacity r (cap-space r-1)=cap-(nextHead r+rightRoom r+2) := by omega
  simpa only [he,hf] using run r word (cap-space r-1) left right

theorem run_blank_tail (r : Registers) (word : BitString) (left : List Symbol) :
    ∃ k, k ≤ runtime r word.length ∧ ∃ actual,
      steps machine ⟨.running machine.start,tape (fields r) 0 word 0 left []⟩ k =
        ⟨.halted .accept,actual⟩ ∧ TapeEquiv actual (tape (outputFields r) 0 word 0 left []) := by
  obtain ⟨k,hk,ht⟩ := run r word 0 left []
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv machine
    (tape_blank_tail (fields r) 0 word (space r+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (tape_blank_tail _ _ _ _ left)⟩

def ofTransition (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n) : Registers :=
  ⟨old,next,n,width,head,Encoding.encodeMachineState q,Encoding.encodeSymbol s,
    Encoding.encodeMachineState tr.nextState,Encoding.encodeSymbol tr.write,
    ⟨Encoding.encodeDir tr.move,Encoding.encodeDir_lt tr.move⟩⟩

theorem decoded_metadata (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n) :
    (fields (ofTransition old next width q head s tr)).drop 7 =
      [Encoding.encodeTransition tr/12,(Encoding.encodeTransition tr%12)/3,(Encoding.encodeTransition tr%12)%3] := by
  rw [TransitionMetadata.encoded_fields]
  rfl

def sourceRegisters (r : Registers) : TransitionIndexSource.Registers :=
  ⟨r.old,r.next,r.states,r.width,r.head,r.oldState,r.nextState,r.readSymbol,r.writeSymbol,
    nextHead r,r.nextState*12+r.writeSymbol*3+r.direction.val,r.head,rightRoom r⟩

theorem sourceRegisters_transition (old next width : Nat) (q : MachineState n) (head : Nat) (s : Symbol) (tr : Transition n) :
    sourceRegisters (ofTransition old next width q head s tr) = TransitionIndexSource.ofTransition old next width q head s tr := by
  simp only [sourceRegisters,ofTransition,nextHead,UnaryDirectionMove.position_encoded,rightRoom,
    TransitionIndexSource.ofTransition,Encoding.encodeTransition]

end PNP.Intuitionistic.SATArithmetic.TransitionPositionSource
