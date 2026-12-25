import PNP.TM.PreservingBlockLookup
import PNP.TM.PreservingListSkip
import PNP.TM.StrictChoiceLookup

/-! Locate a raw running-state row in the frozen four-list table format.
The fixed controller checks the row count before entering any row. Each
row scan preserves all four counted lists, including empty lists. -/
namespace PNP.TM.PreservingRowLookup

open PNP.Strings PNP.Complexity SegmentScan

abbrev Row := List Nat × List Nat × List Nat × List Nat

def bits (r : Row) : BitString := PrefixCode.nat.list.encode r.1 ++
  PrefixCode.nat.list.encode r.2.1 ++ PrefixCode.nat.list.encode r.2.2.1 ++
  PrefixCode.nat.list.encode r.2.2.2

def pair : TM 18 := seq PreservingListSkip.machine PreservingListSkip.machine
def skip : TM 36 := seq pair pair

def Scan (M : TM n) (word : BitString) (budget : Nat) : Prop :=
  ∀ older rest, ∃ k, k ≤ budget ∧
    steps M ⟨.running M.start,fromRight older (word.map bitToSymbol++rest)⟩ k =
      ⟨.halted .accept,fromRight ((word.map bitToSymbol).reverse++older) rest⟩

theorem scan_seq (M : TM n) (N : TM m) (a b : BitString) (x y : Nat)
    (ha : Scan M a x) (hb : Scan N b y) : Scan (seq M N) (a++b) (x+y) := by
  intro older rest
  obtain ⟨j,hj,ht⟩ := ha older (b.map bitToSymbol++rest)
  obtain ⟨k,hk,hu⟩ := hb ((a.map bitToSymbol).reverse++older) rest
  obtain ⟨l,hl,hv⟩ := seq_bounded_runs M N _ _ _ j k .accept ht hu
  exact ⟨l,by omega,by simpa only [List.map_append,List.reverse_append,List.append_assoc] using hv⟩

theorem list_scan (values : List Nat) (cap : Nat)
    (h : (PrefixCode.nat.list.encode values).length ≤ cap) :
    Scan PreservingListSkip.machine (PrefixCode.nat.list.encode values) (2*cap*cap) := by
  intro older rest
  obtain ⟨k,hk,ht⟩ := PreservingListSkip.run values older rest
  exact ⟨k,Nat.le_trans hk (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) h),ht⟩

theorem skip_scan (r : Row) (cap : Nat) (h : (bits r).length ≤ cap) :
    Scan skip (bits r) (8*cap*cap) := by
  have hl : (PrefixCode.nat.list.encode r.1).length + (PrefixCode.nat.list.encode r.2.1).length +
      (PrefixCode.nat.list.encode r.2.2.1).length + (PrefixCode.nat.list.encode r.2.2.2).length ≤ cap := by
    simpa only [bits,List.length_append] using h
  have a := list_scan r.1 cap (by omega)
  have b := list_scan r.2.1 cap (by omega)
  have c := list_scan r.2.2.1 cap (by omega)
  have d := list_scan r.2.2.2 cap (by omega)
  have hp := scan_seq pair pair _ _ _ _ (scan_seq _ _ _ _ _ _ a b) (scan_seq _ _ _ _ _ _ c d)
  simpa only [skip,bits,List.append_assoc,show 2*cap*cap+2*cap*cap+(2*cap*cap+2*cap*cap) = 8*cap*cap by simp only [Nat.mul_assoc]; omega] using hp

theorem list_nonempty (values : List Nat) : ∃ b later, PrefixCode.nat.list.encode values = b::later := by
  obtain ⟨b,later,he⟩ := PreservingChoiceLookup.nat_nonempty values.length
  exact ⟨b,later++StrictChoiceLookup.items values,by rw [StrictChoiceLookup.list_eq,he,List.cons_append]⟩

theorem nonempty (r : Row) : ∃ b later, bits r = b::later := by
  obtain ⟨b,later,he⟩ := list_nonempty r.1
  refine ⟨b,later++PrefixCode.nat.list.encode r.2.1++PrefixCode.nat.list.encode r.2.2.1++
    PrefixCode.nat.list.encode r.2.2.2,?_⟩
  simp only [bits,he,List.cons_append]

def items := PreservingBlockLookup.items bits
def table (rows : List Row) := PrefixCode.encodeNat rows.length ++ items rows

theorem items_append (xs ys : List Row) : items (xs++ys) = items xs++items ys :=
  PreservingBlockLookup.items_append bits xs ys

theorem items_cons (r : Row) (rows : List Row) : items (r::rows) = bits r++items rows := rfl

def loop : TM 49 := PreservingBlockLookup.machine skip
def lookup : TM 50 := seq PreservingChoiceLookup.field loop
def machine : TM 66 := seq StrictChoiceGuard.machine lookup

def inputTape (before : BitString) (index : Nat) (rows : List Row) (older rest : List Symbol) :=
  StrictChoiceGuard.input before index rows.length older ((items rows).map bitToSymbol++rest)
def selectedPrefix (before : BitString) (count : Nat) (leading : List Row) :=
  StrictChoiceLookup.headerPrefix before count ++ items leading

def outputTape (before : BitString) (count : Nat) (leading remaining : List Row) (older rest : List Symbol) :=
  RemoteCounter.layout (selectedPrefix before count leading) 0 leading.length older
    ((items remaining).map bitToSymbol++rest)

theorem input_eq (before : BitString) (index : Nat) (rows : List Row) (older rest : List Symbol) :
    inputTape before index rows older rest = RemoteCounter.layout (before++[false]) 0 index older
      ((table rows).map bitToSymbol++rest) := by
  simp only [inputTape,StrictChoiceGuard.input,StrictChoiceGuard.layout,table,PrefixCode.encodeNat,
    List.replicate_zero,List.append_nil,List.map_append,List.map_replicate,List.map_cons,bitToSymbol,
    List.append_assoc,List.cons_append,List.nil_append]

def runtime (before index count cap : Nat) := StrictChoiceLookup.guardRuntime before index+count+1+
  index*(8*cap*cap)+(index+1)*(4*cap+5)
def polynomial : Polynomial := [13,22,8,8]

theorem valid (before : BitString) (leading : List Row) (row : Row) (trailing : List Row)
    (older rest : List Symbol) (cap : Nat)
    (hcap : before.length+1+(table (leading++row::trailing)).length ≤ cap) :
    ∃ k, k ≤ runtime before.length leading.length (leading++row::trailing).length cap ∧
      steps machine ⟨.running machine.start,inputTape before leading.length (leading++row::trailing) older rest⟩ k =
        ⟨.halted .accept,outputTape before (leading++row::trailing).length leading (row::trailing) older rest⟩ := by
  let rows := leading++row::trailing
  have hi : leading.length < rows.length := by simp only [rows,List.length_append,List.length_cons]; omega
  obtain ⟨a,ha,ht⟩ := StrictChoiceGuard.valid before leading.length rows.length older
    ((items rows).map bitToSymbol++rest) hi
  have hu := PreservingChoiceLookup.field_run rows.length
    (((before++[false]).map bitToSymbol).reverse++ .mark::RemoteCounter.frame 0 leading.length older)
    ((items rows).map bitToSymbol++rest)
  have hh : steps PreservingChoiceLookup.field
      ⟨.running PreservingChoiceLookup.field.start,inputTape before leading.length rows older rest⟩ (rows.length+1) =
      ⟨.halted .accept,RemoteCounter.layout (StrictChoiceLookup.headerPrefix before rows.length) 0 leading.length older
        ((items rows).map bitToSymbol++rest)⟩ := by
    simpa only [input_eq,table,List.map_append,List.append_assoc,StrictChoiceLookup.headerPrefix,
      RemoteCounter.layout,List.reverse_append] using hu
  have hlen : before.length+1+(rows.length+1+((items leading).length+(bits row).length+(items trailing).length)) ≤ cap := by
    simpa only [table,rows,items_append,items_cons,List.length_append,PrefixCode.encodeNat_length,Nat.add_assoc] using hcap
  obtain ⟨first,later,he⟩ := nonempty row
  obtain ⟨b,hb,hv⟩ := PreservingBlockLookup.run_capped skip bits nonempty cap (8*cap*cap)
    (fun r hr => skip_scan r cap hr) leading (StrictChoiceLookup.headerPrefix before rows.length) 0 first older
    (later.map bitToSymbol++(items trailing).map bitToSymbol++rest)
    (by change (StrictChoiceLookup.headerPrefix before rows.length).length+(items leading).length ≤ cap
        simp only [StrictChoiceLookup.headerPrefix,List.length_append,List.length_cons,List.length_nil,PrefixCode.encodeNat_length]
        omega) (by omega)
  have hv' : steps loop ⟨.running loop.start,RemoteCounter.layout (StrictChoiceLookup.headerPrefix before rows.length)
      0 leading.length older ((items rows).map bitToSymbol++rest)⟩ b =
      ⟨.halted .accept,outputTape before rows.length leading (row::trailing) older rest⟩ := by
    simpa only [rows,items_append,items_cons,he,List.map_append,List.map_cons,List.append_assoc,List.cons_append,
      outputTape,selectedPrefix,Nat.zero_add] using hv
  obtain ⟨c,hc,hw⟩ := seq_bounded_runs PreservingChoiceLookup.field loop _ _ _ (rows.length+1) b .accept hh hv'
  obtain ⟨k,hk,hr⟩ := seq_bounded_runs StrictChoiceGuard.machine lookup _ _ _ a c .accept ht hw
  exact ⟨k,by change k ≤ runtime before.length leading.length rows.length cap
              simp only [runtime,StrictChoiceLookup.guardRuntime]; omega,hr⟩

theorem runtime_le (before index count cap : Nat) (hb : before+1 ≤ cap) (hi : index ≤ cap)
    (hc : count+1 ≤ cap) : runtime before index count cap ≤ polynomial.eval cap := by
  have h1 := Nat.mul_le_mul hi hi
  have h2 := Nat.mul_le_mul hb (show index+1 ≤ cap+1 by omega)
  have h3 := Nat.mul_le_mul_right (4*cap+5) (show index+1 ≤ cap+1 by omega)
  have h4 := Nat.mul_le_mul_right (8*cap*cap) hi
  have he : polynomial.eval cap = 8*cap*cap*cap+8*cap*cap+22*cap+13 := by
    simp [polynomial,Polynomial.eval,Nat.mul_add,Nat.mul_comm,Nat.add_comm]
  simp only [runtime,StrictChoiceLookup.guardRuntime,he,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at *
  rw [Nat.mul_left_comm cap 4 cap] at h3
  rw [Nat.mul_left_comm cap 8 (cap*cap)] at h4
  omega

theorem valid_polynomial (before : BitString) (leading : List Row) (row : Row) (trailing : List Row)
    (older rest : List Symbol) (cap : Nat)
    (hcap : before.length+1+(table (leading++row::trailing)).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧
      steps machine ⟨.running machine.start,inputTape before leading.length (leading++row::trailing) older rest⟩ k =
        ⟨.halted .accept,outputTape before (leading++row::trailing).length leading (row::trailing) older rest⟩ := by
  obtain ⟨k,hk,ht⟩ := valid before leading row trailing older rest cap hcap
  have hc : before.length+1+((leading++row::trailing).length+1) ≤ cap := by
    simp only [table,List.length_append,PrefixCode.encodeNat_length] at hcap ⊢
    omega
  have hi : leading.length < (leading++row::trailing).length := by simp only [List.length_append,List.length_cons]; omega
  exact ⟨k,Nat.le_trans hk (runtime_le _ _ _ _ (by omega) (by omega) (by omega)),ht⟩

theorem invalid (before : BitString) (count excess : Nat) (older payload : List Symbol) :
    ∃ k, k ≤ 2*count*count+2*(before.length+1)*count+5*count+1 ∧
      steps machine ⟨.running machine.start,StrictChoiceGuard.input before (count+excess) count older payload⟩ k =
        ⟨.halted .reject,StrictChoiceGuard.layout (before++[false]) count excess 0 older payload⟩ := by
  obtain ⟨a,ha,ht⟩ := StrictChoiceGuard.invalid before count excess older payload
  obtain ⟨k,hk,hr⟩ := seq_bounded_reject StrictChoiceGuard.machine lookup _ _ a ht
  exact ⟨k,by omega,hr⟩

theorem valid_index (before : BitString) (rows : List Row) (index : Nat) (older rest : List Symbol) (cap : Nat)
    (hi : index < rows.length) (hcap : before.length+1+(table rows).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧
      steps machine ⟨.running machine.start,inputTape before index rows older rest⟩ k =
        ⟨.halted .accept,outputTape before rows.length (rows.take index) (rows.drop index) older rest⟩ := by
  have hdrop := List.drop_eq_getElem_cons hi
  have hsplit : rows.take index ++ rows[index] :: rows.drop (index+1) = rows := by
    rw [← hdrop,List.take_append_drop]
  have hlen : (rows.take index).length = index := List.length_take_of_le (by omega)
  have hr := valid_polynomial before (rows.take index) rows[index] (rows.drop (index+1)) older rest cap (by
    rw [hsplit]; exact hcap)
  rw [hsplit,hlen,← hdrop] at hr
  exact hr

theorem invalid_polynomial (before : BitString) (index : Nat) (rows : List Row) (older rest : List Symbol) (cap : Nat)
    (hi : rows.length ≤ index) (hcap : before.length+1+(table rows).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧
      steps machine ⟨.running machine.start,inputTape before index rows older rest⟩ k =
        ⟨.halted .reject,StrictChoiceGuard.layout (before++[false]) rows.length (index-rows.length) 0 older
          ((items rows).map bitToSymbol++rest)⟩ := by
  obtain ⟨k,hk,ht⟩ := invalid before rows.length (index-rows.length) older ((items rows).map bitToSymbol++rest)
  have he : rows.length+(index-rows.length) = index := by omega
  rw [he] at ht
  have hcount : rows.length+1 ≤ cap := by
    simp only [table,List.length_append,PrefixCode.encodeNat_length] at hcap
    omega
  have hsmall : 2*rows.length*rows.length+2*(before.length+1)*rows.length+5*rows.length+1 ≤
      runtime before.length rows.length rows.length cap := by
    simp only [runtime,StrictChoiceLookup.guardRuntime,Nat.mul_add,Nat.mul_one]
    omega
  exact ⟨k,Nat.le_trans hk (Nat.le_trans hsmall (runtime_le _ _ _ _ (by
    simp only [table,List.length_append,PrefixCode.encodeNat_length] at hcap; omega) (by omega) hcount)),ht⟩

theorem decision (before : BitString) (rows : List Row) (index : Nat) (older rest : List Symbol) (cap : Nat)
    (hcap : before.length+1+(table rows).length ≤ cap) :
    ∃ k, k ≤ polynomial.eval cap ∧ ∃ output,
      steps machine ⟨.running machine.start,inputTape before index rows older rest⟩ k =
        ⟨.halted (if index < rows.length then .accept else .reject),output⟩ := by
  by_cases hi : index < rows.length
  · obtain ⟨k,hk,ht⟩ := valid_index before rows index older rest cap hi hcap
    exact ⟨k,hk,_,by simpa only [hi,↓reduceIte] using ht⟩
  · obtain ⟨k,hk,ht⟩ := invalid_polynomial before index rows older rest cap (by omega) hcap
    exact ⟨k,hk,_,by simpa only [hi,↓reduceIte] using ht⟩

theorem accepts_iff_lt (before : BitString) (rows : List Row) (index : Nat) (older rest : List Symbol) :
    (∃ k, (steps machine ⟨.running machine.start,inputTape before index rows older rest⟩ k).state = .halted .accept) ↔
      index < rows.length := by
  obtain ⟨k,_,output,ht⟩ := decision before rows index older rest (before.length+1+(table rows).length) (by omega)
  constructor
  · rintro ⟨j,hj⟩
    by_cases hi : index < rows.length
    · exact hi
    · have hk : (steps machine ⟨.running machine.start,inputTape before index rows older rest⟩ k).state = .halted .reject := by
        simpa only [hi,↓reduceIte] using congrArg Config.state ht
      have heq := congrArg Config.state (steps_eq_of_halted ⟨.accept,hj⟩ ⟨.reject,hk⟩)
      rw [hj,hk] at heq
      cases heq
  · intro hi
    exact ⟨k,by simpa only [hi,↓reduceIte] using congrArg Config.state ht⟩

-- Symbol selection starts with a separately prepared exterior symbol index.
-- It has no encoded list-of-lists header: a raw row has exactly four lists.
def symbolIndex : Symbol → Nat
  | .zero => 0 | .one => 1 | .blank => 2 | .mark => 3

def leadingLists (r : Row) : Symbol → List (List Nat)
  | .zero => [] | .one => [r.1] | .blank => [r.1,r.2.1] | .mark => [r.1,r.2.1,r.2.2.1]
def remainingLists (r : Row) : Symbol → List (List Nat)
  | .zero => [r.1,r.2.1,r.2.2.1,r.2.2.2]
  | .one => [r.2.1,r.2.2.1,r.2.2.2]
  | .blank => [r.2.2.1,r.2.2.2]
  | .mark => [r.2.2.2]
def listBits := PreservingBlockLookup.items PrefixCode.nat.list.encode

theorem symbol_split (r : Row) (s : Symbol) :
    bits r = listBits (leadingLists r s) ++ listBits (remainingLists r s) := by
  cases s <;> simp only [bits,listBits,leadingLists,remainingLists,PreservingBlockLookup.items,
    List.append_nil,List.nil_append,List.append_assoc]

theorem leading_length (r : Row) (s : Symbol) : (leadingLists r s).length = symbolIndex s := by
  cases s <;> rfl

theorem bits_length (r : Row) : 4 ≤ (bits r).length := by
  simp only [bits,List.length_append,StrictChoiceLookup.list_length]
  omega

def symbolMachine : TM 22 := PreservingBlockLookup.machine PreservingListSkip.machine
def symbolPolynomial : Polynomial := [20,16,6]

theorem symbol_run (r : Row) (s : Symbol) (before : BitString) (older rest : List Symbol) (cap : Nat)
    (hcap : before.length+(bits r).length ≤ cap) :
    ∃ k, k ≤ symbolPolynomial.eval cap ∧
      steps symbolMachine ⟨.running symbolMachine.start,
        RemoteCounter.layout before 0 (symbolIndex s) older ((bits r).map bitToSymbol++rest)⟩ k =
        ⟨.halted .accept,RemoteCounter.layout (before++listBits (leadingLists r s)) 0 (symbolIndex s) older
          ((listBits (remainingLists r s)).map bitToSymbol++rest)⟩ := by
  have hlen := bits_length r
  have hi : symbolIndex s ≤ 3 := by cases s <;> decide
  have hrem : ∃ b later, listBits (remainingLists r s) = b::later := by
    have aux (value : List Nat) (trailing : List (List Nat)) : ∃ b later, listBits (value::trailing) = b::later := by
      obtain ⟨b,later,he⟩ := list_nonempty value
      exact ⟨b,later++listBits trailing,by simp only [listBits,PreservingBlockLookup.items,he,List.cons_append]⟩
    cases s
    · exact aux r.1 _
    · exact aux r.2.1 _
    · exact aux r.2.2.1 _
    · exact aux r.2.2.2 _
  obtain ⟨first,later,he⟩ := hrem
  obtain ⟨k,hk,ht⟩ := PreservingBlockLookup.run_capped PreservingListSkip.machine PrefixCode.nat.list.encode
    list_nonempty cap (2*cap*cap) (fun v hv => list_scan v cap hv) (leadingLists r s) before 0 first older
    (later.map bitToSymbol++rest)
    (by change before.length+(listBits (leadingLists r s)).length ≤ cap
        rw [symbol_split r s,List.length_append] at hcap; omega)
    (by rw [leading_length]; omega)
  refine ⟨k,?_,?_⟩
  · rw [leading_length] at hk
    have h1 := Nat.mul_le_mul_right (2*cap*cap) hi
    have h2 := Nat.mul_le_mul_right (4*cap+5) (show symbolIndex s+1 ≤ 4 by omega)
    have hp : symbolPolynomial.eval cap = 6*cap*cap+16*cap+20 := by
      simp [symbolPolynomial,Polynomial.eval,Nat.mul_add,Nat.mul_comm,Nat.add_comm]
    rw [hp]
    simp only [Nat.mul_add,Nat.mul_assoc] at hk h1 h2 ⊢
    omega
  · simpa only [leading_length,Nat.zero_add,symbol_split r s,he,List.map_append,List.map_cons,
      List.cons_append,List.append_assoc] using ht

end PNP.TM.PreservingRowLookup
