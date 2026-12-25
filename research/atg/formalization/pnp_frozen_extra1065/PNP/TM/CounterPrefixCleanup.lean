import PNP.TM.RemoteStateClear

/-! Remove the two unary prefix fields created by counter promotion. The
original master anchor is restored, both fields and their old outer anchor
are erased, and the head returns to the original master's first cell. -/
namespace PNP.TM.CounterPrefixCleanup

open PNP.Strings SegmentScan Tape

def machine : TM 4 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,_ => ⟨.running 1,s,.left⟩
    | 1,.mark => ⟨.running 2,.blank,.right⟩
    | 2,.one => ⟨.running 2,.blank,.right⟩
    | 2,.zero => ⟨.running 3,.blank,.right⟩
    | 3,.one => ⟨.running 3,.blank,.right⟩
    | 3,.zero => ⟨.halted .accept,.mark,.right⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

def inputTape (outer inner : Nat) (left rest : List Symbol) :=
  fromRight (.mark::left) ((PrefixCode.encodeNat outer++PrefixCode.encodeNat inner).map bitToSymbol++rest)
def outputTape (outer inner : Nat) (left rest : List Symbol) :=
  fromRight (.mark::(List.replicate (outer+inner+2) .blank++left)) rest

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j+k) = e := by
  rw [steps_add,h,g]

theorem run (outer inner : Nat) (left rest : List Symbol) :
    steps machine ⟨.running machine.start,inputTape outer inner left rest⟩ (outer+inner+4) =
      ⟨.halted .accept,outputTape outer inner left rest⟩ := by
  let R := List.replicate inner Symbol.one++ .zero::rest
  have h0 : steps machine ⟨.running machine.start,inputTape outer inner left rest⟩ 2 =
      ⟨.running 2,fromRight (.blank::left) (List.replicate outer .one++ .zero::R)⟩ := by
    simp only [inputTape,PrefixCode.encodeNat,List.map_append,List.map_replicate,List.map_cons,
      bitToSymbol,List.append_assoc,List.cons_append,List.nil_append]
    cases outer <;> rfl
  have h1 := scan_right machine 2 (fun _ => .blank) (List.replicate outer .one) (.blank::left) (.zero::R) (by
    intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_replicate,List.reverse_replicate,List.length_replicate] at h1
  have h2 := step_right machine 2 .zero .blank (.running 3)
    (List.replicate outer .blank++ .blank::left) R rfl
  have h3 := scan_right machine 3 (fun _ => .blank) (List.replicate inner .one)
    (.blank::(List.replicate outer .blank++ .blank::left)) (.zero::rest) (by
    intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_replicate,List.reverse_replicate,List.length_replicate] at h3
  have h4 := step_right machine 3 .zero .mark (.halted .accept)
    (List.replicate inner .blank++ .blank::(List.replicate outer .blank++ .blank::left)) rest rfl
  have ht := chain (chain (chain (chain h0 h1) (k:=1) h2) h3) (k:=1) h4
  have he : List.replicate inner Symbol.blank++ .blank::(List.replicate outer .blank++ .blank::left) =
      List.replicate (outer+inner+2) .blank++left := by
    have rep (a b : Nat) : List.replicate a Symbol.blank++List.replicate b .blank = List.replicate (a+b) .blank := by
      induction a with
      | zero => simp only [List.replicate_zero,List.nil_append,Nat.zero_add]
      | succ a ih => simp only [List.replicate_succ,List.cons_append,ih,Nat.succ_add]
    have ho : List.replicate outer Symbol.blank++ .blank::left = List.replicate (outer+1) .blank++left := by
      rw [List.replicate_succ']; simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [ho,← List.cons_append,← List.replicate_succ,← List.append_assoc,rep]
    congr 2; omega
  simpa only [he,show 2+outer+1+inner+1 = outer+inner+4 by omega,outputTape] using ht

theorem output_equiv (outer inner : Nat) (rest : List Symbol) :
    TapeEquiv (outputTape outer inner [] rest) (fromRight [.mark] rest) := by
  have he := RemoteStateClear.output_equiv [] (outer+inner+1) rest
  simpa only [outputTape,RemoteStateClear.outputTape,RetainedStart.copyTape,List.map_nil,List.reverse_nil,
    List.nil_append,List.replicate_zero,List.append_nil,Nat.add_assoc] using he

end PNP.TM.CounterPrefixCleanup
