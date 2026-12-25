import PNP.TM.UnaryFieldSubtract
import PNP.TM.FiniteDispatch
import PNP.TM.Encoding
import PNP.TM.FiniteWindow

/-! Read a unary direction field and update its inner head-position register.
The direction stays on tape. All three branches share one fixed 55-state
machine, including the saturating left move at zero. -/
namespace PNP.TM.UnaryDirectionMove

open PNP.Strings PNP.Complexity Tape SegmentScan FramedOutput UnaryFieldOutput

def done (r : Fin 3) : Fin 10 := ⟨7+r.val,by omega⟩
def decoder : TM 10 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.mark => ⟨.running 1,.mark,.right⟩
    | 1,.one => ⟨.running 2,.one,.right⟩
    | 2,.one => ⟨.running 3,.one,.right⟩
    | 1,.mark => ⟨.running 4,.mark,.left⟩
    | 2,.mark => ⟨.running 5,.mark,.left⟩
    | 3,.mark => ⟨.running 6,.mark,.left⟩
    | 4,.one => ⟨.running 4,.one,.left⟩
    | 5,.one => ⟨.running 5,.one,.left⟩
    | 6,.one => ⟨.running 6,.one,.left⟩
    | 4,.mark => ⟨.running 7,.mark,.stay⟩
    | 5,.mark => ⟨.running 8,.mark,.stay⟩
    | 6,.mark => ⟨.running 9,.mark,.stay⟩
    | 7,_ | 8,_ | 9,_ => ⟨.halted .accept,s,.stay⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

theorem decode_run (r : Fin 3) (rest left : List Symbol) :
    steps decoder ⟨.running decoder.start,FramedSourceLoop.inputTape r.val rest left⟩ (2*r.val+3) =
      ⟨.running (done r),FramedSourceLoop.inputTape r.val rest left⟩ := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hr with rfl | rfl | rfl <;> rfl

def exits (q : Fin 10) : Option (Fin 3) := if h : 7 ≤ q.val then some ⟨q.val-7,by omega⟩ else none
theorem exits_done (r : Fin 3) : exits (done r) = some r := by simp [exits,done]

theorem exits_safe (q : Fin 10) (s : Symbol) (next : Fin 10)
    (h : (decoder.transition q s).nextState = .running next) : exits q = none := by
  by_cases hq : 7 ≤ q.val
  · have he : q=7 ∨ q=8 ∨ q=9 := by omega
    rcases he with rfl | rfl | rfl <;> simp [decoder] at h
  · simp [exits,hq]

def bodySize (r : Fin 3) : Nat := if r.val=0 then 15 else if r.val=1 then 14 else 1
def body (r : Fin 3) : TM (bodySize r) :=
  if h0 : r.val=0 then by simpa only [bodySize,h0,↓reduceIte] using UnaryFieldSubtract.pred 1
  else if h1 : r.val=1 then by simpa only [bodySize,h0,h1,↓reduceIte] using UnaryFieldArithmetic.addBody 1
  else by simpa only [bodySize,h0,h1,↓reduceIte] using Repeat.done

theorem body_bound : ∀ r, bodySize r ≤ 15 := by decide
def machine : TM 55 := FiniteDispatch.machine decoder exits body body_bound
def position (head : Nat) (r : Fin 3) : Nat := if r.val=0 then head-1 else if r.val=1 then head+1 else head
def bodyRuntime (head written : Nat) (r : Fin 3) : Nat := 2*r.val+2*head+4*written+13

theorem body_run (head : Nat) (r : Fin 3) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ bodyRuntime head word.length r ∧
      steps (body r) ⟨.running (body r).start,tape [r.val] head word (spare+2) left right⟩ k =
        ⟨.halted .accept,tape [r.val] (position head r) word (spare+2+head-position head r) left right⟩ := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hr with rfl | rfl | rfl
  · obtain ⟨k,hk,ht⟩ := UnaryFieldSubtract.pred_run [0] head word (spare+1) left right
    have he : spare+1+min head 1+1 = spare+2+head-(head-1) := by omega
    refine ⟨k,by simp only [bodyRuntime,UnaryFieldSubtract.predRuntime,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at *; omega,?_⟩
    change steps (UnaryFieldSubtract.pred 1)
      ⟨.running (UnaryFieldSubtract.pred 1).start,tape [0] head word (spare+2) left right⟩ k =
      ⟨.halted .accept,tape [0] (head-1) word (spare+2+head-(head-1)) left right⟩
    rw [he] at ht
    simpa only [show spare+1+1=spare+2 from by omega] using ht
  · obtain ⟨k,hk,ht⟩ := UnaryFieldArithmetic.addBody_run [1] head word spare left right
    have he : spare+2+head-(head+1) = spare+1 := by omega
    refine ⟨k,by simp only [bodyRuntime,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at *; omega,?_⟩
    change steps (UnaryFieldArithmetic.addBody 1)
      ⟨.running (UnaryFieldArithmetic.addBody 1).start,tape [1] head word (spare+2) left right⟩ k =
      ⟨.halted .accept,tape [1] (head+1) word (spare+2+head-(head+1)) left right⟩
    simpa only [he] using ht
  · refine ⟨1,by simp only [bodyRuntime]; omega,?_⟩
    change steps Repeat.done ⟨.running Repeat.done.start,tape [2] head word (spare+2) left right⟩ 1 =
      ⟨.halted .accept,tape [2] head word (spare+2+head-head) left right⟩
    rw [Nat.add_sub_cancel]
    rfl

def runtime (head written : Nat) (r : Fin 3) : Nat := 4*r.val+2*head+4*written+17

theorem run (head : Nat) (r : Fin 3) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime head word.length r ∧
      steps machine ⟨.running machine.start,tape [r.val] head word (spare+2) left right⟩ k =
        ⟨.halted .accept,tape [r.val] (position head r) word (spare+2+head-position head r) left right⟩ := by
  have hp := FiniteDispatch.prefix_run decoder exits body body_bound exits_safe _ _ _ _
    (decode_run r (data [] head word (spare+2) right) left)
  obtain ⟨a,ha,ht⟩ := body_run head r word spare left right
  obtain ⟨b,hb,hu⟩ := FiniteDispatch.exit_run decoder exits body body_bound (done r) r (exits_done r) _ _ a .accept ht
  exact ⟨2*r.val+3+b,by simp only [runtime,bodyRuntime] at *; omega,chain hp hu⟩

def throughRuntime (before : List Nat) (head written : Nat) (r : Fin 3) : Nat :=
  runtime head written r+2*before.sum+4*before.length

theorem through_run (before : List Nat) (head : Nat) (r : Fin 3) (word : BitString) (spare : Nat)
    (left right : List Symbol) :
    ∃ k, k ≤ throughRuntime before head word.length r ∧
      steps (through machine before.length) ⟨.running (through machine before.length).start,
        tape (before ++ [r.val]) head word (spare+2) left right⟩ k =
        ⟨.halted .accept,tape (before ++ [r.val]) (position head r) word
          (spare+2+head-position head r) left right⟩ := by
  obtain ⟨a,ha,ht⟩ := run head r word spare (frame before left) right
  obtain ⟨k,hk,hr⟩ := through_transform_run machine before [r.val] [r.val] head (position head r) word word
    (spare+2) (spare+2+head-position head r) left right a ht
  exact ⟨k,by simp only [throughRuntime]; omega,hr⟩

theorem position_encoded (head : Nat) (direction : Direction) :
    position head ⟨Encoding.encodeDir direction,Encoding.encodeDir_lt direction⟩ =
      FiniteWindow.nextPosition head direction := by cases direction <;> rfl

def polynomial : Polynomial := [17,4]
theorem runtime_le (before : List Nat) (head written limit : Nat) (r : Fin 3)
    (h : before.sum+before.length+r.val+head+written ≤ limit) :
    throughRuntime before head written r ≤ polynomial.eval limit := by
  simp only [throughRuntime,runtime,polynomial,Polynomial.eval]
  omega

end PNP.TM.UnaryDirectionMove
