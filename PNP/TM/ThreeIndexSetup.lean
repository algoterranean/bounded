import PNP.TM.ThreeIndexCopy
import PNP.TM.RemoteCounter

/-! Build the three temporary exterior indices from an unchanged persistent
bank on the right. Reflection reuses actual copy machines, then a fixed scan
returns to the original master start. The left workspace is implicit blank
tape; the right bank, output, reserved output space and frame survive. -/
namespace PNP.TM.ThreeIndexSetup

open PNP.Strings PNP.Complexity SegmentScan MarkedFieldOutput FixedFrameScan Tape

def fields (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol) :=
  MarkedFieldMirror.fields (ThreeIndexCopy.bank q s a preceding middle output)

def stack (q s a capacity : Nat) (left : List Symbol) :=
  RemoteCounter.frame 0 q (RemoteCounter.frame 0 s (RemoteCounter.frame 0 a (List.replicate capacity .blank++left)))

def enter : TM 4 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,_ => ⟨.running 1,s,.left⟩
    | 1,.mark => ⟨.running 2,.mark,.left⟩
    | 2,.blank => ⟨.running 3,.mark,.right⟩
    | 3,.mark => ⟨.halted .accept,.mark,.stay⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

def exit : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .mark => ⟨.halted .accept,.mark,.right⟩
    | _ => ⟨.halted .reject,s,.stay⟩

def forward : TM 16 := seq enter (rightMachine 11)
def copying : TM 313 := seq forward (TapeMirror.machine ThreeIndexCopy.machine)
def returning : TM 24 := seq (backward 11) exit
def machine : TM 337 := seq copying returning

theorem enter_run (first : Symbol) (later left : List Symbol) (capacity : Nat) :
    steps enter ⟨.running enter.start,fromRight (.mark::(List.replicate (capacity+1) .blank++left)) (first::later)⟩ 4 =
      ⟨.halted .accept,FramedSourceLoop.marked (first::later) (.mark::(List.replicate capacity .blank++left))⟩ := by rfl

theorem exit_run (payload left : List Symbol) :
    steps exit ⟨.running exit.start,FramedSourceLoop.marked payload left⟩ 1 =
      ⟨.halted .accept,fromRight (.mark::left) payload⟩ :=
  step_right exit 0 .mark .mark (.halted .accept) left payload rfl

theorem bank_length (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol)
    (h : preceding.length = 5) : (ThreeIndexCopy.bank q s a preceding middle output).length = 11 := by
  simp only [ThreeIndexCopy.bank,ThreeIndexCopy.beforeQ,ThreeIndexCopy.afterQ,unary_length,
    List.length_append,List.length_cons,List.length_nil,h]

theorem bank_volume (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol) :
    volume (ThreeIndexCopy.bank q s a preceding middle output) = q+s+a+volume preceding+middle.length+output.length := by
  simp only [ThreeIndexCopy.bank,ThreeIndexCopy.beforeQ,ThreeIndexCopy.afterQ,volume_append,unary_volume,volume_cons,
    show volume [] = 0 by rfl,List.length_nil,List.sum_cons,List.sum_nil]
  omega

theorem bank_clean (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol)
    (hp : Clean preceding) (hm : ∀ x ∈ middle, x ≠ .mark) (ho : ∀ x ∈ output, x ≠ .mark) :
    Clean (ThreeIndexCopy.bank q s a preceding middle output) := by
  have hc : Clean [output,[]] := by
    intro f hf x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · exact ho x hx
    · cases hx
  have hm' : Clean [middle] := by
    intro f hf x hx; have hf' := List.mem_singleton.mp hf; subst f; exact hm x hx
  exact clean_append (clean_append (clean_append (clean_append (unary_clean _) hc) (unary_clean _)) (unary_clean _))
    (clean_append hp hm')

def runtime (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol) :=
  ThreeIndexCopy.runtime q s a preceding middle output+2*volume (fields q s a preceding middle output)+40

theorem run (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol) (spare : Nat)
    (left right : List Symbol) (hlen : preceding.length = 5) (hp : Clean preceding)
    (hm : ∀ x ∈ middle, x ≠ .mark) (ho : ∀ x ∈ output, x ≠ .mark) :
    ∃ k, k ≤ runtime q s a preceding middle output ∧
      steps machine ⟨.running machine.start,fromRight (.mark::(List.replicate (q+s+a+spare+4) .blank++left))
        (data (fields q s a preceding middle output) right)⟩ k =
        ⟨.halted .accept,fromRight (.mark::stack q s a (spare+1) left)
          (data (fields q s a preceding middle output) right)⟩ := by
  let F := fields q s a preceding middle output
  let B := ThreeIndexCopy.bank q s a preceding middle output
  have hf : F.length = 11 := by
    dsimp only [F,fields]; rw [MarkedFieldMirror.fields_length]; exact bank_length _ _ _ _ _ _ hlen
  have hc : Clean F := MarkedFieldMirror.clean B (bank_clean _ _ _ _ _ _ hp hm ho)
  have hne : ∃ first later, data F right = first::later := by
    cases hF : F with
    | nil => simp only [hF,List.length_nil] at hf; omega
    | cons f fs =>
      cases f with
      | nil => exact ⟨.mark,data fs right,rfl⟩
      | cons x xs => exact ⟨x,xs++ .mark::data fs right,rfl⟩
  obtain ⟨first,later,heq⟩ := hne
  have he := enter_run first later left (q+s+a+spare+3)
  rw [← heq] at he
  have ht := forward_run F right (.mark::(List.replicate (q+s+a+spare+3) .blank++left)) hc
  rw [hf] at ht
  obtain ⟨i,hi,hi'⟩ := seq_bounded_runs enter (rightMachine 11) _ _ _ 4 (volume F+11+1) .accept he ht
  obtain ⟨j,hj,hj'⟩ := ThreeIndexCopy.run q s a preceding middle output spare right left hlen hp hm ho
  have hmrun := MarkedFieldMirror.reflected_run ThreeIndexCopy.machine _ _ j hj'
  have input_mirror (rest : List Symbol) : TapeMirror.tape (tape B rest right) = FramedSourceLoop.marked right (frame F rest) := by
    have h := MarkedFieldMirror.inner_tape F rest right
    simpa only [F,fields,MarkedFieldMirror.fields_twice] using h
  have hstack : data (unary [q,s]) (RemoteAdd.suffix a [] (spare+1) left) = stack q s a (spare+1) left := by
    simp only [unary,List.map_cons,List.map_nil,data,RemoteAdd.suffix,stack,RemoteCounter.frame,List.replicate_zero,
      List.nil_append,List.map_nil]
  have output_mirror : TapeMirror.tape (tape (B++unary [q,s]) (RemoteAdd.suffix a [] (spare+1) left) right) =
      FramedSourceLoop.marked right (frame F (stack q s a (spare+1) left)) := by
    have he : tape (B++unary [q,s]) (RemoteAdd.suffix a [] (spare+1) left) right =
        tape B (data (unary [q,s]) (RemoteAdd.suffix a [] (spare+1) left)) right := by
      simp only [tape,data_append]
    rw [he,hstack,input_mirror]
  dsimp only [B] at input_mirror output_mirror
  have hmrun' : steps (TapeMirror.machine ThreeIndexCopy.machine)
      ⟨.running (TapeMirror.machine ThreeIndexCopy.machine).start,
        FramedSourceLoop.marked right (frame F (.mark::(List.replicate (q+s+a+spare+3) .blank++left)))⟩ j =
      ⟨.halted .accept,FramedSourceLoop.marked right (frame F (stack q s a (spare+1) left))⟩ := by
    rw [output_mirror,input_mirror] at hmrun
    simpa only [RemoteAdd.suffix,List.replicate_zero,List.nil_append,List.map_nil] using hmrun
  obtain ⟨l,hl,hl'⟩ := seq_bounded_runs forward (TapeMirror.machine ThreeIndexCopy.machine) _ _ _ i j .accept hi' hmrun'
  obtain ⟨b,hb,hb'⟩ := backward_run F right (stack q s a (spare+1) left) hc
  rw [hf] at hb hb'
  obtain ⟨c,hc',hc''⟩ := seq_bounded_runs (backward 11) exit _ _ _ b 1 .accept hb'
    (exit_run (data F right) (stack q s a (spare+1) left))
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs copying returning _ _ _ l c .accept hl' hc''
  exact ⟨k,by change k ≤ ThreeIndexCopy.runtime q s a preceding middle output+2*volume F+40; omega,hr⟩

def polynomial : Polynomial := [242,216,48]

theorem runtime_le (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol) (n : Nat)
    (hlen : preceding.length = 5)
    (hn : q+s+a+volume preceding+middle.length+output.length+11 ≤ n) :
    runtime q s a preceding middle output ≤ polynomial.eval n := by
  have h := ThreeIndexCopy.runtime_le q s a preceding middle output n hlen hn
  have hv : volume (fields q s a preceding middle output) ≤ n := by
    rw [fields,MarkedFieldMirror.volume_fields,bank_volume]; omega
  have hp : polynomial.eval n = ThreeIndexCopy.polynomial.eval (2*n+2)+2*n+40 := by
    simp [polynomial,ThreeIndexCopy.polynomial,Polynomial.eval,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    omega
  rw [runtime,hp]
  omega

theorem fields_eq (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol) :
    fields q s a preceding middle output = [middle.reverse]++MarkedFieldMirror.fields preceding++
      unary [q,s,0]++[output.reverse]++unary [a] := by
  simp only [fields,ThreeIndexCopy.bank,ThreeIndexCopy.beforeQ,ThreeIndexCopy.afterQ,
    MarkedFieldMirror.fields_append,MarkedFieldMirror.fields_cons,
    show MarkedFieldMirror.fields [] = [] by rfl,unary,List.reverse_nil,List.reverse_replicate,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.append_assoc,
    List.replicate_zero]

private theorem fromRight_equiv (a b rest : List Symbol) (h : ListEquiv a b) :
    TapeEquiv (fromRight a rest) (fromRight b rest) := by
  cases rest <;> exact ⟨rfl,h,ListEquiv.refl _⟩

theorem input_blank (payload : List Symbol) (capacity : Nat) :
    TapeEquiv (fromRight (.mark::List.replicate capacity .blank) payload) (fromRight [.mark] payload) :=
  fromRight_equiv _ _ _ (FramedOutput.trailing_blanks_equiv [.mark] capacity)

theorem output_blank (q s a capacity : Nat) (payload : List Symbol) :
    TapeEquiv (fromRight (.mark::stack q s a capacity []) payload)
      (fromRight (.mark::stack q s a 0 []) payload) := by
  have h := FramedOutput.trailing_blanks_equiv (.mark::stack q s a 0 []) capacity
  apply fromRight_equiv
  simpa only [stack,RemoteCounter.frame,List.replicate_zero,List.nil_append,List.append_nil,
    List.cons_append,List.append_assoc] using h

/-- No explicit left reservation is an input premise: the caller's blank
exterior supplies it physically. Every retained field and the right frame
remain exactly where they were. -/
theorem run_blank (q s a : Nat) (preceding : List (List Symbol)) (middle output : List Symbol)
    (right : List Symbol) (hlen : preceding.length = 5) (hp : Clean preceding)
    (hm : ∀ x ∈ middle, x ≠ .mark) (ho : ∀ x ∈ output, x ≠ .mark) :
    ∃ k, k ≤ runtime q s a preceding middle output ∧ ∃ actual,
      steps machine ⟨.running machine.start,fromRight [.mark] (data (fields q s a preceding middle output) right)⟩ k =
        ⟨.halted .accept,actual⟩ ∧
      TapeEquiv actual (fromRight (.mark::stack q s a 0 []) (data (fields q s a preceding middle output) right)) := by
  obtain ⟨k,hk,ht⟩ := run q s a preceding middle output 0 [] right hlen hp hm ho
  simp only [List.append_nil,Nat.add_zero] at ht
  obtain ⟨actual,ha,he⟩ := run_of_tapeEquiv machine (input_blank _ (q+s+a+4)).symm ht
  exact ⟨k,hk,actual,ha,he.trans (output_blank _ _ _ _ _)⟩

end PNP.TM.ThreeIndexSetup
