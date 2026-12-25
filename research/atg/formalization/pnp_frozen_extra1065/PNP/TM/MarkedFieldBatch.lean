import PNP.TM.MarkedFieldAccess
import PNP.TM.Repeat

/-! A fixed list of source positions compiles to actual unary field copies.
The source values remain tape data. All original fields and binary output
are preserved, and every appended field is included in the space bound. -/
namespace PNP.TM.MarkedFieldBatch

open PNP.Strings PNP.Complexity Tape FramedOutput MarkedFieldOutput FixedFrameScan

def operation (depth source : Nat) := MarkedFieldCopy.append source (depth-(source+1))
def states {n : Nat} (_ : TM n) := n
def size : Nat → List Nat → Nat
  | _, [] => 1
  | depth, source::sources => states (operation depth source)+size (depth+1) sources
def machine : (depth : Nat) → (sources : List Nat) → TM (size depth sources)
  | _, [] => Repeat.done
  | depth, source::sources => seq (operation depth source) (machine (depth+1) sources)

inductive Reads (fields : List (List Symbol)) : List Nat → List Nat → Prop
  | nil : Reads fields [] []
  | cons {source count : Nat} {sources counts : List Nat} :
      (source<fields.length ∧ fields[source]?=some (List.replicate count .one)) →
      Reads fields sources counts → Reads fields (source::sources) (count::counts)

theorem reads_append (fields extra : List (List Symbol)) (sources counts : List Nat)
    (h : Reads fields sources counts) : Reads (fields++extra) sources counts := by
  induction h with
  | nil => exact .nil
  | @cons source count sources counts hv ht ih =>
      refine .cons ⟨by simp only [List.length_append]; omega,?_⟩ ih
      rw [List.getElem?_append_left hv.1]; exact hv.2

def runtime : List (List Symbol) → List Nat → List Nat → Nat → Nat
  | fields, source::sources, count::counts, written =>
      MarkedFieldAccess.appendRuntime fields source count written+
        runtime (fields++[List.replicate count .one]) sources counts written
  | _, _, _, _ => 1
def space (counts : List Nat) := counts.sum+counts.length

theorem run (fields : List (List Symbol)) (sources counts : List Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) (hc : Clean fields) (h : Reads fields sources counts) :
    ∃ k, k≤runtime fields sources counts word.length ∧
      steps (machine fields.length sources) ⟨.running (machine fields.length sources).start,
        tape fields (RemoteAdd.suffix 0 word (space counts+spare+1) right) left⟩ k=
          ⟨.halted .accept,tape (fields++unary counts) (RemoteAdd.suffix 0 word (spare+1) right) left⟩ := by
  induction sources generalizing fields counts with
  | nil =>
      cases h
      refine ⟨1,Nat.le_refl _,?_⟩
      simp only [machine,space,List.sum_nil,List.length_nil,Nat.zero_add,unary,List.map_nil,List.append_nil]
      rfl
  | cons source sources ih =>
      cases h with
      | @cons _ count _ counts hv ht =>
          obtain ⟨a,ha,haRun⟩ := MarkedFieldAccess.append_run fields ⟨source,hv.1⟩ count word
            (space counts+spare) left right rfl hc hv.2
          have hc' : Clean (fields++[List.replicate count .one]) := clean_append hc (unary_clean [count])
          obtain ⟨b,hb,hbRun⟩ := ih (fields++[List.replicate count .one]) counts hc'
            (reads_append fields _ sources counts ht)
          rw [List.length_append,List.length_cons,List.length_nil] at hbRun
          obtain ⟨k,hk,hr⟩ := seq_bounded_runs (operation fields.length source)
            (machine (fields.length+1) sources) _ _ _ a b .accept haRun hbRun
          change a≤MarkedFieldAccess.appendRuntime fields source count word.length at ha
          refine ⟨k,by simp only [runtime]; omega,?_⟩
          have hin : count+(space counts+spare)+2=space (count::counts)+spare+1 := by
            simp only [space,List.sum_cons,List.length_cons]; omega
          simpa only [hin,unary,List.map_cons,List.append_assoc,List.cons_append,List.nil_append] using hr

def polynomial (count : Nat) : Polynomial := Polynomial.add [1]
  (Polynomial.scalarMul count MarkedFieldCopy.appendPolynomial)

theorem runtime_le (fields : List (List Symbol)) (sources counts : List Nat) (written limit : Nat)
    (hr : Reads fields sources counts) (h : volume fields+fields.length+space counts+written≤limit) :
    runtime fields sources counts written≤(polynomial sources.length).eval limit := by
  have hsum : runtime fields sources counts written≤sources.length*MarkedFieldCopy.appendPolynomial.eval limit+1 := by
    induction sources generalizing fields counts with
    | nil => cases hr; simp only [runtime,List.length_nil,Nat.zero_mul,Nat.zero_add,Nat.le_refl]
    | cons source sources ih =>
        cases hr with
        | @cons _ count _ counts hv ht =>
            have ha := MarkedFieldAccess.appendRuntime_le fields source count written limit hv.1 hv.2 (by omega)
            have hb := ih (fields++[List.replicate count .one]) counts
              (reads_append fields _ sources counts ht) (by
                simp only [volume_append,volume_cons,List.length_replicate,show volume []=0 from rfl,
                  List.length_append,List.length_cons,List.length_nil,Nat.add_zero,space,List.sum_cons] at *
                omega)
            simp only [runtime,List.length_cons,Nat.add_mul,Nat.one_mul]
            omega
  simpa only [polynomial,Polynomial.eval_add,Polynomial.eval_scalarMul,Polynomial.eval,
    Nat.mul_zero,Nat.add_zero,Nat.add_comm 1] using hsum

theorem run_blank_tail (fields : List (List Symbol)) (sources counts : List Nat) (word : BitString)
    (left : List Symbol) (hc : Clean fields) (h : Reads fields sources counts) :
    ∃ k, k≤runtime fields sources counts word.length ∧ ∃ actual,
      steps (machine fields.length sources) ⟨.running (machine fields.length sources).start,
        tape fields (RemoteAdd.suffix 0 word 0 []) left⟩ k=⟨.halted .accept,actual⟩ ∧
          TapeEquiv actual (tape (fields++unary counts) (RemoteAdd.suffix 0 word 0 []) left) := by
  obtain ⟨k,hk,ht⟩ := run fields sources counts word 0 left [] hc h
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv (machine fields.length sources)
    (MarkedFieldAccess.tape_blank_tail fields 0 word (space counts+0+1) left).symm ht
  exact ⟨k,hk,actual,ha,he.trans (MarkedFieldAccess.tape_blank_tail _ _ _ _ _)⟩

end PNP.TM.MarkedFieldBatch
