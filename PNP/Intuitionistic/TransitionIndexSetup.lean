import PNP.TM.ThreeIndexSetup
import PNP.Intuitionistic.TransitionTableCycle

/-! Populate the temporary row/symbol/action stack from the actual seven-field
context and a persistent action counter beyond the output reservation. All
three sources remain on tape. Existing source bytes and both reservations
remain unchanged; the left stack uses the implicit blank exterior. -/
namespace PNP.Intuitionistic.SATArithmetic.TransitionIndexSetup

open PNP.Strings PNP.TM PNP.Complexity TransitionPositionSource
open MarkedFieldOutput FixedFrameScan

def firstFive (r : Registers) := [r.old,r.next,r.states,r.width,r.head]
def preceding (r : Registers) := MarkedFieldMirror.fields (unary (firstFive r))
def span (master : BitString) (gap : Nat) := master.map bitToSymbol++List.replicate gap Symbol.blank
def outputSpan (word : BitString) (capacity : Nat) := word.map bitToSymbol++List.replicate capacity Symbol.blank

def persistent (action : Nat) (right : List Symbol) := .mark::(List.replicate action Symbol.one++ .mark::right)
def source (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol) :=
  span master gap++ .mark::UnaryFieldOutput.data (TransitionDecodedCycle.context r) 0 word capacity (persistent action right)

def inputTape (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol) :=
  SegmentScan.fromRight [.mark] (source r master word gap capacity action right)
def outputTape (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol) :=
  RemoteCounter.layout [] 0 r.oldState (RemoteCounter.frame 0 r.readSymbol (RemoteCounter.frame 0 action []))
    (source r master word gap capacity action right)

def machine : TM 337 := ThreeIndexSetup.machine

theorem context_eq (r : Registers) : TransitionDecodedCycle.context r = firstFive r++[r.oldState,r.readSymbol] := rfl

theorem fields_eq (r : Registers) (master word : BitString) (gap capacity action : Nat) :
    ThreeIndexSetup.fields r.oldState r.readSymbol action (preceding r) (span master gap).reverse (outputSpan word capacity).reverse =
      [span master gap]++unary (TransitionDecodedCycle.context r)++[[],outputSpan word capacity]++unary [action] := by
  rw [ThreeIndexSetup.fields_eq]
  simp only [preceding,MarkedFieldMirror.fields_twice,List.reverse_reverse,context_eq,unary_append]
  simp only [unary,List.map_cons,List.map_nil,List.replicate_zero,List.cons_append,List.nil_append,List.append_assoc]

theorem data_eq (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol) :
    data (ThreeIndexSetup.fields r.oldState r.readSymbol action (preceding r) (span master gap).reverse (outputSpan word capacity).reverse) right =
      source r master word gap capacity action right := by
  rw [fields_eq]
  simp only [data_append,data,TransitionDecodedCycle.context,unary,List.map_cons,List.map_nil,source,outputSpan,persistent,
    UnaryFieldOutput.data,RemoteAdd.suffix,List.map_nil,List.replicate_zero,List.nil_append,List.append_assoc]

theorem span_clean (word : BitString) (capacity : Nat) : ∀ x ∈ span word capacity, x ≠ .mark := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx; cases b <;> decide
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx; decide

def runtime (r : Registers) (master word : BitString) (gap capacity action : Nat) :=
  ThreeIndexSetup.runtime r.oldState r.readSymbol action (preceding r) (span master gap).reverse (outputSpan word capacity).reverse

theorem run (r : Registers) (master word : BitString) (gap capacity action : Nat) (right : List Symbol) :
    ∃ k, k ≤ runtime r master word gap capacity action ∧ ∃ actual,
      steps machine ⟨.running machine.start,inputTape r master word gap capacity action right⟩ k =
        ⟨.halted .accept,actual⟩ ∧ Tape.TapeEquiv actual (outputTape r master word gap capacity action right) := by
  have hp : Clean (preceding r) := MarkedFieldMirror.clean _ (unary_clean _)
  have hl : (preceding r).length = 5 := by simp only [preceding,MarkedFieldMirror.fields_length,unary_length,firstFive]; rfl
  obtain ⟨k,hk,actual,ht,he⟩ := ThreeIndexSetup.run_blank r.oldState r.readSymbol action (preceding r)
    (span master gap).reverse (outputSpan word capacity).reverse right hl hp
    (by intro x hx; exact span_clean master gap x (List.mem_reverse.mp hx))
    (by intro x hx; exact span_clean word capacity x (List.mem_reverse.mp hx))
  rw [data_eq] at ht he
  exact ⟨k,hk,actual,ht,by simpa only [outputTape,RemoteCounter.layout,ThreeIndexSetup.stack,
    List.replicate_zero,List.nil_append,List.append_nil,List.map_nil,List.reverse_nil] using he⟩

def polynomial : Polynomial := ThreeIndexSetup.polynomial

theorem runtime_le (r : Registers) (master word : BitString) (gap capacity action n : Nat)
    (h : (TransitionDecodedCycle.context r).sum+master.length+gap+word.length+capacity+action+11 ≤ n) :
    runtime r master word gap capacity action ≤ polynomial.eval n := by
  have hp : volume (preceding r) = (firstFive r).sum := by
    rw [preceding,MarkedFieldMirror.volume_fields,unary_volume]
  apply ThreeIndexSetup.runtime_le
  · simp only [preceding,MarkedFieldMirror.fields_length,unary_length,firstFive]; rfl
  · simp only [hp,span,outputSpan,List.length_reverse,List.length_append,List.length_map,List.length_replicate]
    rw [context_eq,List.sum_append_nat] at h
    simp only [List.sum_cons,List.sum_nil] at h
    omega

end PNP.Intuitionistic.SATArithmetic.TransitionIndexSetup
