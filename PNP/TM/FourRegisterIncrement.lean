import PNP.TM.RemoteOuterIncrement
import PNP.TM.RemoteMultiply

/-! Increment the first of four unary registers, preserving the three inner
registers, binary output and exterior frames. One reserved blank is shifted
through exactly four fields by fixed finite control. -/
namespace PNP.TM.FourRegisterIncrement

open PNP.Strings SegmentScan FramedOutput

def fields (middle factor index : Nat) (word : BitString) : List (List Symbol) :=
  [(word.map bitToSymbol).reverse,List.replicate index .one,List.replicate factor .one,List.replicate middle .one]

theorem fields_clean (middle factor index : Nat) (word : BitString) : FixedFrameScan.Clean (fields middle factor index word) := by
  intro field hf s hs
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    cases b <;> decide
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; decide
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; decide
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; decide

def embed (q : Fin 30) : Fin 39 := ⟨q.val,by omega⟩
def resume : HaltState → MachineState 39
  | .accept => .running 36
  | .reject => .halted .reject
def machine : TM 39 where
  start := 30
  transition := fun q s =>
    if h : q.val<30 then
      let tr := (FieldHoleShift.machine 4).transition ⟨q.val,h⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState,tr.write,tr.move⟩
    else match q.val,s with
    | 30,.mark => ⟨.running 31,.mark,.right⟩
    | 31,.one => ⟨.running 31,.one,.right⟩
    | 31,.mark => ⟨.running 32,.mark,.right⟩
    | 32,.one => ⟨.running 32,.one,.right⟩
    | 32,.mark => ⟨.running 33,.mark,.right⟩
    | 33,.one => ⟨.running 33,.one,.right⟩
    | 33,.mark => ⟨.running 34,.mark,.right⟩
    | 34,.one => ⟨.running 34,.one,.right⟩
    | 34,.mark => ⟨.running 35,.mark,.right⟩
    | 35,.zero | 35,.one => ⟨.running 35,s,.right⟩
    | 35,.blank => ⟨.running (embed (FieldHoleShift.machine 4).start),.blank,.stay⟩
    | 36,.mark => ⟨.running 37,.mark,.left⟩
    | 37,.blank => ⟨.running 38,.one,.left⟩
    | 38,.one => ⟨.running 38,.one,.left⟩
    | 38,.mark => ⟨.halted .accept,.mark,.stay⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

theorem embedded_transition (q : Fin 30) (s : Symbol) :
    machine.transition (embed q) s=
      ⟨Subroutine.mapState embed resume ((FieldHoleShift.machine 4).transition q s).nextState,
        ((FieldHoleShift.machine 4).transition q s).write,((FieldHoleShift.machine 4).transition q s).move⟩ := by
  simp [machine,embed,q.isLt]

theorem enter (count middle factor index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps machine ⟨.running machine.start,RemoteMultiply.inputTape count middle factor index word (spare+1) left right⟩
      (count+middle+factor+index+word.length+6)=
      ⟨.running (embed (FieldHoleShift.machine 4).start),
        fromRight (FieldHoleShift.word (fields middle factor index word)++(List.replicate count .one++ .mark::left))
          (.blank::(List.replicate spare .blank++right))⟩ := by
  let rest := word.map bitToSymbol++ .blank::(List.replicate spare .blank++right)
  let suffix := List.replicate index Symbol.one++ .mark::rest
  let inner := List.replicate factor Symbol.one++ .mark::suffix
  let older := List.replicate count Symbol.one++ .mark::left
  let middleLeft := List.replicate middle Symbol.one++ .mark::older
  let factorLeft := List.replicate factor Symbol.one++ .mark::middleLeft
  let indexLeft := List.replicate index Symbol.one++ .mark::factorLeft
  have h0 := step_right machine 30 .mark .mark (.running 31) left
    (List.replicate count .one++ .mark::(List.replicate middle .one++ .mark::inner)) rfl
  have h1 := scan_right machine 31 id (List.replicate count .one) (.mark::left)
    (.mark::(List.replicate middle .one++ .mark::inner)) (by
      intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id,List.reverse_replicate,List.length_replicate] at h1
  have h2 := step_right machine 31 .mark .mark (.running 32) older
    (List.replicate middle .one++ .mark::inner) rfl
  have h3 := scan_right machine 32 id (List.replicate middle .one) (.mark::older) (.mark::inner) (by
    intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id,List.reverse_replicate,List.length_replicate] at h3
  have h4 := step_right machine 32 .mark .mark (.running 33) middleLeft inner rfl
  have h5 := scan_right machine 33 id (List.replicate factor .one) (.mark::middleLeft) (.mark::suffix) (by
    intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id,List.reverse_replicate,List.length_replicate] at h5
  have h6 := step_right machine 33 .mark .mark (.running 34) factorLeft suffix rfl
  have h7 := scan_right machine 34 id (List.replicate index .one) (.mark::factorLeft) (.mark::rest) (by
    intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id,List.reverse_replicate,List.length_replicate] at h7
  have h8 := step_right machine 34 .mark .mark (.running 35) indexLeft rest rfl
  have h9 := scan_bits_right machine 35 word (.mark::indexLeft) (.blank::(List.replicate spare .blank++right))
    (by intro b; cases b <;> rfl)
  have h10 : steps machine ⟨.running 35,
      fromRight ((word.map bitToSymbol).reverse++ .mark::indexLeft) (.blank::(List.replicate spare .blank++right))⟩ 1=
      ⟨.running (embed (FieldHoleShift.machine 4).start),
        fromRight ((word.map bitToSymbol).reverse++ .mark::indexLeft) (.blank::(List.replicate spare .blank++right))⟩ := rfl
  have ht := chain (chain (chain (chain (chain (chain (chain (chain (chain (chain
    (j := 1) h0 h1) (k := 1) h2) h3) (k := 1) h4) h5) (k := 1) h6) h7) (k := 1) h8) h9) h10
  simpa [RemoteMultiply.inputTape,RemoteAdd.suffix,FramedFor.inputTape,fields,FieldHoleShift.word,rest,suffix,inner,
    older,middleLeft,factorLeft,indexLeft,List.append_assoc,List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

theorem leave (count middle factor index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    steps machine ⟨.running 36,
      fromRight (.blank::(List.replicate count .one++ .mark::left))
        ((FieldHoleShift.word (fields middle factor index word)).reverse++List.replicate spare .blank++right)⟩ (count+3)=
      ⟨.halted .accept,RemoteMultiply.inputTape (count+1) middle factor index word spare left right⟩ := by
  let rest := List.replicate middle Symbol.one++ .mark::(List.replicate factor Symbol.one++ .mark::
    (List.replicate index Symbol.one++ .mark::(word.map bitToSymbol++List.replicate spare .blank++right)))
  have h0 := step_left machine 36 .mark .mark (.running 37) (.blank::(List.replicate count .one++ .mark::left)) rest rfl
  have h1 := step_fromLeft machine 37 .blank .one (.running 38) (List.replicate count .one++ .mark::left) (.mark::rest) rfl
  have h2 := scan_left machine 38 id (List.replicate count .one) (.mark::left) (.one:: .mark::rest) (by
    intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id,List.reverse_replicate,List.length_replicate] at h2
  have h3 : steps machine ⟨.running 38,fromLeft (.mark::left) (List.replicate count .one++ .one:: .mark::rest)⟩ 1=
      ⟨.halted .accept,RemoteMultiply.inputTape (count+1) middle factor index word spare left right⟩ := by
    have hh : steps machine ⟨.running 38,fromLeft (.mark::left) (List.replicate count .one++ .one:: .mark::rest)⟩ 1=
        ⟨.halted .accept,fromRight left (.mark::(List.replicate count .one++ .one:: .mark::rest))⟩ := rfl
    simpa [RemoteMultiply.inputTape,RemoteAdd.suffix,FramedFor.inputTape,rest,List.replicate_succ',List.append_assoc] using hh
  have ht := chain (chain (chain (j := 1) h0 (k := 1) h1) h2) h3
  simpa [fields,FieldHoleShift.word,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,rest,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

def runtime (count middle factor index written : Nat) := 2*count+4*middle+4*factor+4*index+4*written+22

theorem run (count middle factor index : Nat) (word : BitString) (spare : Nat) (left right : List Symbol) :
    ∃ k, k≤runtime count middle factor index word.length ∧
      steps machine ⟨.running machine.start,RemoteMultiply.inputTape count middle factor index word (spare+1) left right⟩ k=
        ⟨.halted .accept,RemoteMultiply.inputTape (count+1) middle factor index word spare left right⟩ := by
  have ht := FieldHoleShift.run (fields middle factor index word) (List.replicate count .one++ .mark::left)
    (List.replicate spare .blank++right) rfl (fields_clean middle factor index word)
  obtain ⟨a,ha,hu⟩ := Subroutine.bounded_run (FieldHoleShift.machine 4) machine embed resume embedded_transition _ _ _ .accept ht
  refine ⟨count+middle+factor+index+word.length+6+a+(count+3),?_,?_⟩
  · simp only [fields,FieldHoleShift.word,List.length_append,List.length_reverse,List.length_map,List.length_cons,
      List.length_nil,List.length_replicate] at ha
    simp only [runtime]; omega
  · exact chain (chain (enter count middle factor index word spare left right) hu)
      (by simpa only [List.append_assoc] using leave count middle factor index word spare left right)

end PNP.TM.FourRegisterIncrement
