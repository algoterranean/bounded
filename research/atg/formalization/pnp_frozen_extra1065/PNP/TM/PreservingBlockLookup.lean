import PNP.TM.PreservingChoiceLookup

/-! A concrete finite controller for indexed traversal of variable-length
blocks. The supplied block scanner is an actual fixed-state TM; its exact
tape contract is used to prove the controller's run. The exterior counter
and all crossed bits are restored. A caller must guard the list count. -/

namespace PNP.TM.PreservingBlockLookup

open PNP.Strings SegmentScan

def counterEmbed (q : Fin 13) : Fin (13+n) := ⟨q.val, by omega⟩
def blockEmbed (q : Fin n) : Fin (13+n) := ⟨13+q.val, by omega⟩
def counterResume (M : TM n) : HaltState → MachineState (13+n)
  | .accept => .running (blockEmbed M.start)
  | .reject => .halted .accept
def blockResume : HaltState → MachineState (13+n)
  | .accept => .running (counterEmbed RemoteCounter.machine.start)
  | .reject => .halted .reject

def machine (M : TM n) : TM (13+n) where
  start := counterEmbed RemoteCounter.machine.start
  transition := fun q s =>
    if h : q.val < 13 then
      let tr := RemoteCounter.machine.transition ⟨q.val,h⟩ s
      ⟨Subroutine.mapState counterEmbed (counterResume M) tr.nextState,tr.write,tr.move⟩
    else
      let tr := M.transition ⟨q.val-13,by omega⟩ s
      ⟨Subroutine.mapState blockEmbed blockResume tr.nextState,tr.write,tr.move⟩

theorem counter_transition (M : TM n) (q : Fin 13) (s : Symbol) :
    (machine M).transition (counterEmbed q) s =
      ⟨Subroutine.mapState counterEmbed (counterResume M) (RemoteCounter.machine.transition q s).nextState,
        (RemoteCounter.machine.transition q s).write,(RemoteCounter.machine.transition q s).move⟩ := by
  simp [machine,counterEmbed,q.isLt]

theorem block_transition (M : TM n) (q : Fin n) (s : Symbol) :
    (machine M).transition (blockEmbed q) s =
      ⟨Subroutine.mapState blockEmbed blockResume (M.transition q s).nextState,
        (M.transition q s).write,(M.transition q s).move⟩ := by
  simp [machine,blockEmbed,show ¬13+q.val < 13 by omega]

def items (encode : α → BitString) : List α → BitString
  | [] => []
  | value :: values => encode value ++ items encode values

theorem items_append (encode : α → BitString) (xs ys : List α) :
    items encode (xs++ys) = items encode xs ++ items encode ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,items,ih,List.append_assoc]

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i+j) = e := by
  rw [steps_add,h,g]

/-- The cap and per-block budget occur only in the proof, never in the
controller's states or transitions. The selected next bit is not consumed. -/
theorem run_capped (M : TM n) (encode : α → BitString)
    (nonempty : ∀ value, ∃ b later, encode value = b::later)
    (cap cost : Nat)
    (scan : ∀ value, (encode value).length ≤ cap → ∀ older rest,
      ∃ k, k ≤ cost ∧ steps M ⟨.running M.start,fromRight older ((encode value).map bitToSymbol++rest)⟩ k =
        ⟨.halted .accept,fromRight (((encode value).map bitToSymbol).reverse++older) rest⟩)
    (values : List α) (before : BitString) (used : Nat) (b : Bool) (older rest : List Symbol)
    (hs : before.length+(items encode values).length ≤ cap) (hc : used+values.length ≤ cap) :
    ∃ k, k ≤ values.length*cost+(values.length+1)*(4*cap+5) ∧
      steps (machine M) ⟨.running (machine M).start,RemoteCounter.layout before used values.length older
        ((items encode values).map bitToSymbol++bitToSymbol b::rest)⟩ k =
        ⟨.halted .accept,RemoteCounter.layout (before++items encode values) 0 (used+values.length) older
          (bitToSymbol b::rest)⟩ := by
  induction values generalizing before used with
  | nil =>
    have h0 := RemoteCounter.empty b before used older rest
    obtain ⟨k,hk,ht⟩ := Subroutine.bounded_run RemoteCounter.machine (machine M) counterEmbed (counterResume M)
      (counter_transition M) _ _ _ .reject h0
    refine ⟨k,?_,?_⟩
    · simp only [items,List.length_nil,Nat.add_zero,Nat.zero_add,Nat.zero_mul,Nat.one_mul] at hs hc ⊢
      omega
    · simpa only [items,List.length_nil,List.nil_append,List.map_nil,List.append_nil,Nat.add_zero,counterResume] using ht
  | cons value values ih =>
    let R := (items encode values).map bitToSymbol++bitToSymbol b::rest
    obtain ⟨first,later,he⟩ := nonempty value
    have h0 := RemoteCounter.consume first before used values.length older (later.map bitToSymbol++R)
    have h0' : steps RemoteCounter.machine ⟨.running RemoteCounter.machine.start,
        RemoteCounter.layout before used (values.length+1) older ((encode value).map bitToSymbol++R)⟩
        (2*before.length+2*used+5) = ⟨.halted .accept,
          RemoteCounter.layout before (used+1) values.length older ((encode value).map bitToSymbol++R)⟩ := by
      simpa only [he,List.map_cons,List.cons_append] using h0
    obtain ⟨a,ha,h1⟩ := Subroutine.bounded_run RemoteCounter.machine (machine M) counterEmbed (counterResume M)
      (counter_transition M) _ _ _ .accept h0'
    have hsize : before.length+(encode value).length+(items encode values).length ≤ cap := by
      simpa only [items,List.length_append,Nat.add_assoc] using hs
    obtain ⟨d,hd,h2⟩ := scan value (by omega)
      ((before.map bitToSymbol).reverse++ .mark::RemoteCounter.frame (used+1) values.length older) R
    obtain ⟨e,he',h3⟩ := Subroutine.bounded_run M (machine M) blockEmbed blockResume
      (block_transition M) _ _ _ .accept h2
    obtain ⟨k,hk,h4⟩ := ih (before++encode value) (used+1)
      (by simpa only [List.length_append] using hsize) (by simp only [List.length_cons] at hc; omega)
    refine ⟨a+e+k,?_,?_⟩
    · have hu : used ≤ cap := by simp only [List.length_cons] at hc; omega
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at hk ⊢
      omega
    · have ht := chain (chain h1 h3) (by
        simpa only [RemoteCounter.layout,R,blockResume,List.map_append,List.reverse_append,List.append_assoc] using h4)
      simpa only [items,List.length_cons,counterResume,RemoteCounter.layout,R,List.map_append,
        List.reverse_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

end PNP.TM.PreservingBlockLookup
