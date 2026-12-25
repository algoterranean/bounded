import PNP.TM.RemoteCounter
import PNP.TM.FramedOutputEquiv

/-! Erase a spent/unspent exterior index and return to the binary master's
first cell. The source cursor and every source cell are preserved; the old
cursor position is intentionally abandoned. Both zero and one index cells
are erased, covering strict-guard rejection at equality or excess. -/
namespace PNP.TM.RemoteIndexRewind

open PNP.Strings SegmentScan Tape

def machine : TM 4 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.zero | 0,.one => ⟨.running 1,s,.left⟩
    | 1,.zero | 1,.one => ⟨.running 1,s,.left⟩
    | 1,.mark => ⟨.running 2,.mark,.left⟩
    | 2,.zero | 2,.one => ⟨.running 2,.blank,.left⟩
    | 2,.mark => ⟨.running 3,.blank,.right⟩
    | 3,.blank => ⟨.running 3,.blank,.right⟩
    | 3,.mark => ⟨.halted .accept,.mark,.right⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

def inputTape (before index : BitString) (left rest : List Symbol) :=
  fromRight ((before.map bitToSymbol).reverse++ .mark::(index.map bitToSymbol++ .mark::left)) rest
def outputTape (before : BitString) (count : Nat) (left rest : List Symbol) :=
  fromRight (.mark::(List.replicate (count+1) .blank++left)) (before.map bitToSymbol++rest)

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i=d) (g : steps M d j=e) : steps M c (i+j)=e := by rw [steps_add,h,g]

theorem run (before index : BitString) (b : Bool) (left later : List Symbol) :
    steps machine ⟨.running machine.start,inputTape before index left (bitToSymbol b::later)⟩
      (before.length+2*index.length+4) =
      ⟨.halted .accept,outputTape before index.length left (bitToSymbol b::later)⟩ := by
  let tail := before.map bitToSymbol++bitToSymbol b::later
  let outer := index.map bitToSymbol++ .mark::left
  have h0 := step_left machine 0 (bitToSymbol b) (bitToSymbol b) (.running 1)
    ((before.map bitToSymbol).reverse++ .mark::outer) later (by cases b <;> rfl)
  have h1 := scan_left machine 1 id (before.map bitToSymbol).reverse (.mark::outer) (bitToSymbol b::later) (by
    intro s hs; obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases v <;> rfl)
  simp only [List.map_id,List.reverse_reverse,List.length_reverse,List.length_map] at h1
  have h2 := step_fromLeft machine 1 .mark .mark (.running 2) outer tail rfl
  have h3 := scan_left machine 2 (fun _ => .blank) (index.map bitToSymbol) (.mark::left) (.mark::tail) (by
    intro s hs; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs; cases v <;> rfl)
  have hm (xs : List Symbol) : xs.map (fun _ => Symbol.blank) = List.replicate xs.length .blank := by
    induction xs with
    | nil => rfl
    | cons v vs ih => exact congrArg (Symbol.blank :: ·) ih
  simp only [hm,List.reverse_replicate,List.length_map] at h3
  have h4 := step_right machine 2 .mark .blank (.running 3) left
    (List.replicate index.length .blank++ .mark::tail) rfl
  have h5 := scan_right machine 3 id (List.replicate index.length .blank) (.blank::left) (.mark::tail) (by
    intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id,List.reverse_replicate,List.length_replicate] at h5
  have h6 := step_right machine 3 .mark .mark (.halted .accept)
    (List.replicate index.length .blank++ .blank::left) tail rfl
  have ht := chain (chain (chain (chain (chain (chain (i:=1) h0 h1) (j:=1) h2) h3) (j:=1) h4) h5) (j:=1) h6
  have he : List.replicate index.length Symbol.blank++ .blank::left = List.replicate (index.length+1) .blank++left := by
    rw [List.replicate_succ']; simp only [List.append_assoc,List.cons_append,List.nil_append]
  simpa only [inputTape,outputTape,tail,outer,he,show 1+before.length+1+index.length+1+index.length+1=before.length+2*index.length+4 by omega] using ht

theorem output_equiv (before : BitString) (count : Nat) (rest : List Symbol) :
    TapeEquiv (outputTape before count [] rest) (fromRight [.mark] (before.map bitToSymbol++rest)) := by
  have h := FramedOutput.append_equiv [.mark] (FramedOutput.blanks_equiv (count+1))
  simp only [List.cons_append,List.nil_append,List.append_nil] at h
  simp only [outputTape,List.append_nil]
  cases before.map bitToSymbol++rest <;> exact ⟨rfl,h,ListEquiv.refl _⟩

theorem counter_run (before : BitString) (used remaining : Nat) (b : Bool) (left later : List Symbol) :
    steps machine ⟨.running machine.start,RemoteCounter.layout before used remaining left (bitToSymbol b::later)⟩
      (before.length+2*(used+remaining)+4) =
      ⟨.halted .accept,outputTape before (used+remaining) left (bitToSymbol b::later)⟩ := by
  have h := run before (List.replicate used false++List.replicate remaining true) b left later
  simpa only [inputTape,RemoteCounter.layout,RemoteCounter.frame,List.map_append,List.map_replicate,
    bitToSymbol,List.length_append,List.length_replicate,List.append_assoc] using h

end PNP.TM.RemoteIndexRewind
