import PNP.TM.StrictChoiceGuard
import PNP.TM.PreservingChoiceLookup
import PNP.TM.RemoteStateClear

/-! Strict selection from the frozen unary counted-list encoding. The guard
rejects equality and larger indices before reading the payload. Success skips
the header, selects exactly the indexed unary code, and restores the exterior
index. A final physical eraser can remove that temporary index for the raw
transition decoder. The prefix must end at a preceding zero delimiter. -/

namespace PNP.TM.StrictChoiceLookup

open PNP.Strings PNP.Complexity SegmentScan Tape

def items (values : List Nat) := PrefixCode.encodeItems PrefixCode.nat values
def headerPrefix (before : BitString) (count : Nat) := before ++ [false] ++ PrefixCode.encodeNat count
def selectedPrefix (before : BitString) (count : Nat) (leading : List Nat) := headerPrefix before count ++ items leading

def inputTape (before : BitString) (index : Nat) (values : List Nat) (older rest : List Symbol) :=
  StrictChoiceGuard.input before index values.length older ((items values).map bitToSymbol ++ rest)
def outputTape (before : BitString) (count : Nat) (leading : List Nat) (remaining : List Nat) (older rest : List Symbol) :=
  RemoteCounter.layout (selectedPrefix before count leading) 0 leading.length older ((items remaining).map bitToSymbol ++ rest)

def lookup : TM 15 := seq PreservingChoiceLookup.field PreservingChoiceLookup.machine
def machine : TM 31 := seq StrictChoiceGuard.machine lookup
def withoutIndex : TM 40 := seq machine RemoteStateClear.machine

theorem items_append (before after : List Nat) : items (before ++ after) = items before ++ items after := by
  induction before with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,items,PrefixCode.encodeItems] at *; rw [ih,List.append_assoc]

theorem items_fold (values : List Nat) : PrefixCode.encodeItems PrefixCode.nat values = items values := rfl

theorem items_cons (value : Nat) (trailing : List Nat) :
    items (value :: trailing) = PrefixCode.encodeNat value ++ items trailing := rfl

theorem list_eq (values : List Nat) : PrefixCode.nat.list.encode values =
    PrefixCode.encodeNat values.length ++ items values := rfl

theorem list_length (values : List Nat) : (PrefixCode.nat.list.encode values).length =
    values.length+1+(items values).length := by
  rw [list_eq,List.length_append,PrefixCode.encodeNat_length]

theorem input_eq (before : BitString) (index : Nat) (values : List Nat) (older rest : List Symbol) :
    inputTape before index values older rest =
      RemoteCounter.layout (before ++ [false]) 0 index older
        ((PrefixCode.nat.list.encode values).map bitToSymbol ++ rest) := by
  simp only [inputTape,StrictChoiceGuard.input,StrictChoiceGuard.layout,PrefixCode.list,items,
    PrefixCode.encodeNat,List.replicate_zero,List.append_nil,List.map_append,List.map_replicate,
    List.map_cons,bitToSymbol,List.append_assoc,List.cons_append,List.nil_append]

def guardRuntime (before index : Nat) := 2*index*index+2*(before+1)*(index+1)+10*index+8
def runtime (before index count skipped cap : Nat) :=
  guardRuntime before index+(count+1)+skipped+(index+1)*(4*cap+5)
def polynomial : Polynomial := [13,23,8]

theorem valid (before : BitString) (leading : List Nat) (value : Nat) (trailing : List Nat)
    (older rest : List Symbol) (cap : Nat)
    (hcap : before.length+1+(PrefixCode.nat.list.encode (leading ++ value :: trailing)).length ≤ cap) :
    ∃ k, k ≤ runtime before.length leading.length (leading ++ value :: trailing).length (items leading).length cap ∧
      steps machine ⟨.running machine.start,inputTape before leading.length (leading ++ value :: trailing) older rest⟩ k =
        ⟨.halted .accept,outputTape before (leading ++ value :: trailing).length leading (value :: trailing) older rest⟩ := by
  let values := leading ++ value :: trailing
  have hi : leading.length < values.length := by simp only [values,List.length_append,List.length_cons]; omega
  obtain ⟨a,ha,ht⟩ := StrictChoiceGuard.valid before leading.length values.length older
    ((items values).map bitToSymbol ++ rest) hi
  have hu := PreservingChoiceLookup.field_run values.length
    (((before ++ [false]).map bitToSymbol).reverse ++ .mark :: RemoteCounter.frame 0 leading.length older)
    ((items values).map bitToSymbol ++ rest)
  have hheader : steps PreservingChoiceLookup.field
      ⟨.running PreservingChoiceLookup.field.start,inputTape before leading.length values older rest⟩ (values.length+1) =
      ⟨.halted .accept,RemoteCounter.layout (headerPrefix before values.length) 0 leading.length older
        ((items values).map bitToSymbol ++ rest)⟩ := by
    simpa only [input_eq,list_eq,List.map_append,List.append_assoc,headerPrefix,
      RemoteCounter.layout,List.reverse_append] using hu
  obtain ⟨first,later,he⟩ := PreservingChoiceLookup.nat_nonempty value
  have hs : (headerPrefix before values.length).length+(items leading).length ≤ cap := by
    simp only [headerPrefix,List.length_append,List.length_cons,List.length_nil,PrefixCode.encodeNat_length]
    rw [list_length] at hcap
    have hitems : (items values).length = (items leading).length+(PrefixCode.encodeNat value).length+(items trailing).length := by
      change (items (leading ++ value :: trailing)).length = _
      rw [items_append,items_cons]
      simp only [List.length_append]; omega
    change before.length+1+(values.length+1+(items values).length) ≤ cap at hcap
    omega
  have hc : 0+leading.length ≤ cap := by
    have hc' := PrefixCode.list_length_le_encode PrefixCode.nat values
    change before.length+1+(PrefixCode.nat.list.encode values).length ≤ cap at hcap
    omega
  obtain ⟨b,hb,hv⟩ := PreservingChoiceLookup.run_capped leading (headerPrefix before values.length) 0 first older
    (later.map bitToSymbol ++ (items trailing).map bitToSymbol ++ rest) cap hs hc
  simp only [items_fold] at hv hb
  have hlookup : steps PreservingChoiceLookup.machine
      ⟨.running PreservingChoiceLookup.machine.start,RemoteCounter.layout (headerPrefix before values.length) 0 leading.length older
        ((items values).map bitToSymbol ++ rest)⟩ b =
      ⟨.halted .accept,outputTape before values.length leading (value :: trailing) older rest⟩ := by
    simpa only [values,items_append,items_cons,he,List.map_append,List.map_cons,
      List.append_assoc,List.cons_append,outputTape,selectedPrefix,Nat.zero_add] using hv
  obtain ⟨c,hc',hw⟩ := seq_bounded_runs PreservingChoiceLookup.field PreservingChoiceLookup.machine
    _ _ _ (values.length+1) b .accept hheader hlookup
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs StrictChoiceGuard.machine lookup _ _ _ a c .accept ht hw
  exact ⟨k,by change k ≤ runtime before.length leading.length values.length (items leading).length cap
              simp only [runtime,guardRuntime]; omega,hr⟩

theorem runtime_le (before index count skipped cap : Nat) (hb : before+1 ≤ cap) (hi : index ≤ cap)
    (hc : count+1 ≤ cap) (hs : skipped ≤ cap) : runtime before index count skipped cap ≤ polynomial.eval cap := by
  have h1 := Nat.mul_le_mul hi hi
  have h2 := Nat.mul_le_mul hb (show index+1 ≤ cap+1 by omega)
  have h3 := Nat.mul_le_mul_right (4*cap+5) (show index+1 ≤ cap+1 by omega)
  have he : polynomial.eval cap = 8*cap*cap+23*cap+13 := by
    simp [polynomial,Polynomial.eval,Nat.mul_add,Nat.mul_comm,Nat.add_comm]
  simp only [runtime,guardRuntime,he,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
  rw [Nat.mul_left_comm cap 4 cap] at h3
  omega

theorem valid_polynomial (before : BitString) (leading : List Nat) (value : Nat) (trailing : List Nat)
    (older rest : List Symbol) (cap : Nat)
    (hcap : before.length+1+(PrefixCode.nat.list.encode (leading ++ value :: trailing)).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧
      steps machine ⟨.running machine.start,inputTape before leading.length (leading ++ value :: trailing) older rest⟩ k =
        ⟨.halted .accept,outputTape before (leading ++ value :: trailing).length leading (value :: trailing) older rest⟩ := by
  obtain ⟨k,hk,ht⟩ := valid before leading value trailing older rest cap hcap
  have hcount := PrefixCode.list_length_le_encode PrefixCode.nat (leading ++ value :: trailing)
  have hlen : (leading ++ value :: trailing).length = leading.length+trailing.length+1 := by simp; omega
  have hitems : (items (leading ++ value :: trailing)).length =
      (items leading).length+(PrefixCode.encodeNat value).length+(items trailing).length := by
    rw [items_append,items_cons]
    simp only [List.length_append]; omega
  have hraw : (PrefixCode.nat.list.encode (leading ++ value :: trailing)).length =
      (leading ++ value :: trailing).length+1+(items (leading ++ value :: trailing)).length := by
    exact list_length _
  exact ⟨k,Nat.le_trans hk (runtime_le _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)),ht⟩

/-- On a well-formed counted list, every out-of-range index rejects at the
header terminator, even if another nonempty list follows immediately. -/
theorem invalid (before : BitString) (count excess : Nat) (older payload : List Symbol) :
    ∃ k, k ≤ 2*count*count+2*(before.length+1)*count+5*count+1 ∧
      steps machine ⟨.running machine.start,StrictChoiceGuard.input before (count+excess) count older payload⟩ k =
        ⟨.halted .reject,StrictChoiceGuard.layout (before ++ [false]) count excess 0 older payload⟩ := by
  obtain ⟨a,ha,ht⟩ := StrictChoiceGuard.invalid before count excess older payload
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject StrictChoiceGuard.machine lookup _ _ a ht
  exact ⟨k,by omega,hr⟩

theorem invalid_polynomial (before : BitString) (index : Nat) (values : List Nat) (older rest : List Symbol) (cap : Nat)
    (hi : values.length ≤ index) (hcap : before.length+1+(PrefixCode.nat.list.encode values).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧
      steps machine ⟨.running machine.start,inputTape before index values older rest⟩ k =
        ⟨.halted .reject,StrictChoiceGuard.layout (before ++ [false]) values.length (index-values.length) 0 older
          ((items values).map bitToSymbol ++ rest)⟩ := by
  obtain ⟨k,hk,ht⟩ := invalid before values.length (index-values.length) older ((items values).map bitToSymbol ++ rest)
  have he : values.length+(index-values.length) = index := by omega
  rw [he] at ht
  have hcount := PrefixCode.list_length_le_encode PrefixCode.nat values
  have h1 := Nat.mul_le_mul (show values.length ≤ cap by omega) (show values.length ≤ cap by omega)
  have h2 := Nat.mul_le_mul (show before.length+1 ≤ cap by omega) (show values.length ≤ cap by omega)
  have hp : polynomial.eval cap = 8*cap*cap+23*cap+13 := by
    simp [polynomial,Polynomial.eval,Nat.mul_add,Nat.mul_comm,Nat.add_comm]
  refine ⟨k,?_,ht⟩
  rw [hp]
  simp only [Nat.mul_assoc] at hk ⊢
  omega

theorem valid_index (before : BitString) (values : List Nat) (index : Nat) (older rest : List Symbol) (cap : Nat)
    (hi : index < values.length) (hcap : before.length+1+(PrefixCode.nat.list.encode values).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧
      steps machine ⟨.running machine.start,inputTape before index values older rest⟩ k =
        ⟨.halted .accept,outputTape before values.length (values.take index) (values.drop index) older rest⟩ := by
  have hdrop := List.drop_eq_getElem_cons hi
  have hsplit : values.take index ++ values[index] :: values.drop (index+1) = values := by
    rw [← hdrop,List.take_append_drop]
  have hlen : (values.take index).length = index := List.length_take_of_le (by omega)
  have hr := valid_polynomial before (values.take index) values[index] (values.drop (index+1)) older rest cap (by
    rw [hsplit]; exact hcap)
  rw [hsplit,hlen,← hdrop] at hr
  exact hr

theorem decision (before : BitString) (values : List Nat) (index : Nat) (older rest : List Symbol) (cap : Nat)
    (hcap : before.length+1+(PrefixCode.nat.list.encode values).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧ ∃ output,
      steps machine ⟨.running machine.start,inputTape before index values older rest⟩ k =
        ⟨.halted (if index < values.length then .accept else .reject),output⟩ := by
  by_cases hi : index < values.length
  · obtain ⟨k,hk,ht⟩ := valid_index before values index older rest cap hi hcap
    exact ⟨k,hk,_,by simpa only [hi,↓reduceIte] using ht⟩
  · obtain ⟨k,hk,ht⟩ := invalid_polynomial before index values older rest cap (by omega) hcap
    exact ⟨k,hk,_,by simpa only [hi,↓reduceIte] using ht⟩

/-- No later accepting time can turn an out-of-range index into a valid
selection: the rejecting configuration is absorbing. -/
theorem accepts_iff_lt (before : BitString) (values : List Nat) (index : Nat) (older rest : List Symbol) :
    (∃ k, (steps machine ⟨.running machine.start,inputTape before index values older rest⟩ k).state = .halted .accept) ↔
      index < values.length := by
  obtain ⟨k,_,output,ht⟩ := decision before values index older rest
    (before.length+1+(PrefixCode.nat.list.encode values).length) (by omega)
  constructor
  · rintro ⟨j,hj⟩
    by_cases hi : index < values.length
    · exact hi
    · have hk : (steps machine ⟨.running machine.start,inputTape before index values older rest⟩ k).state = .halted .reject := by
        simpa only [hi,↓reduceIte] using congrArg Config.state ht
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept,hj⟩ ⟨.reject,hk⟩)
      rw [hj,hk] at heq
      cases heq
  · intro hi
    exact ⟨k,by simpa only [hi,↓reduceIte] using congrArg Config.state ht⟩

theorem erase_selected (before : BitString) (count : Nat) (leading : List Nat) (value : Nat) (trailing : List Nat)
    (rest : List Symbol) :
    ∃ output, steps RemoteStateClear.machine
      ⟨.running RemoteStateClear.machine.start,outputTape before count leading (value :: trailing) [] rest⟩
        (2*(selectedPrefix before count leading).length+2*leading.length+5) = ⟨.halted .accept,output⟩ ∧
      TapeEquiv output (RetainedStart.copyTape (selectedPrefix before count leading) 0
        ((items (value :: trailing)).map bitToSymbol ++ rest)) := by
  obtain ⟨b,later,he⟩ := PreservingChoiceLookup.nat_nonempty value
  have ht := RemoteStateClear.clear_exact (selectedPrefix before count leading) leading.length b
    (later.map bitToSymbol ++ (items trailing).map bitToSymbol ++ rest)
  have heq : bitToSymbol b :: (later.map bitToSymbol ++ (items trailing).map bitToSymbol ++ rest) =
      (items (value :: trailing)).map bitToSymbol ++ rest := by
    simp only [items,PrefixCode.encodeItems,PrefixCode.nat,he,List.map_append,List.map_cons,List.cons_append,List.append_assoc]
  rw [heq] at ht
  exact ⟨_,ht,RemoteStateClear.output_equiv _ _ _⟩

def withoutIndexPolynomial : Polynomial := Polynomial.add polynomial [5,4]

theorem withoutIndex_valid (before : BitString) (leading : List Nat) (value : Nat) (trailing : List Nat)
    (rest : List Symbol) (cap : Nat)
    (hcap : before.length+1+(PrefixCode.nat.list.encode (leading ++ value :: trailing)).length ≤ cap) :
    ∃ k, k ≤ withoutIndexPolynomial.eval cap ∧ ∃ output,
      steps withoutIndex ⟨.running withoutIndex.start,inputTape before leading.length (leading ++ value :: trailing) [] rest⟩ k =
        ⟨.halted .accept,output⟩ ∧
      TapeEquiv output (RetainedStart.copyTape (selectedPrefix before (leading ++ value :: trailing).length leading) 0
        ((items (value :: trailing)).map bitToSymbol ++ rest)) := by
  obtain ⟨a,ha,ht⟩ := valid_polynomial before leading value trailing [] rest cap hcap
  obtain ⟨output,hu,he⟩ := erase_selected before (leading ++ value :: trailing).length leading value trailing rest
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs machine RemoteStateClear.machine _ _ _ a
    (2*(selectedPrefix before (leading ++ value :: trailing).length leading).length+2*leading.length+5) .accept ht hu
  have hlen : (selectedPrefix before (leading ++ value :: trailing).length leading).length ≤ cap := by
    simp only [selectedPrefix,headerPrefix,List.length_append,List.length_cons,List.length_nil,PrefixCode.encodeNat_length]
    rw [list_length] at hcap
    have he : (items (leading ++ value :: trailing)).length =
        (items leading).length+(PrefixCode.encodeNat value).length+(items trailing).length := by
      rw [items_append,items_cons]
      simp only [List.length_append]; omega
    simp only [List.length_append,List.length_cons] at hcap
    omega
  have hindex : leading.length ≤ cap := by
    have hh := PrefixCode.list_length_le_encode PrefixCode.nat (leading ++ value :: trailing)
    simp only [List.length_append,List.length_cons] at hh
    omega
  refine ⟨k,?_,output,hr,he⟩
  simp only [withoutIndexPolynomial,Polynomial.eval_add]
  change k ≤ polynomial.eval cap+(5+cap*(4+cap*0))
  omega

/-- A rejected index never invokes the eraser or an eventual decoder. The
partially spent index is retained for the caller's error cleanup. -/
theorem withoutIndex_invalid (before : BitString) (index : Nat) (values : List Nat)
    (rest : List Symbol) (cap : Nat) (hi : values.length ≤ index)
    (hcap : before.length+1+(PrefixCode.nat.list.encode values).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧
      steps withoutIndex ⟨.running withoutIndex.start,inputTape before index values [] rest⟩ k =
        ⟨.halted .reject,StrictChoiceGuard.layout (before ++ [false]) values.length (index-values.length) 0 []
          ((items values).map bitToSymbol ++ rest)⟩ := by
  obtain ⟨a,ha,ht⟩ := invalid_polynomial before index values [] rest cap hi hcap
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject machine RemoteStateClear.machine _ _ a ht
  exact ⟨k,Nat.le_trans hk ha,hr⟩

end PNP.TM.StrictChoiceLookup
