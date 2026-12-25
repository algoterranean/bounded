import PNP.TM.RemoteCounter
import PNP.PrefixCode

/-! Expose the next exterior counter without shifting the master. The old
counter's inner mark becomes its unary terminator, so the old value joins
the preserved binary prefix. The selected binary cursor is restored exactly.
The outer frame, including any next counter, is arbitrary and unchanged. -/
namespace PNP.TM.RemoteCounterPromote

open PNP.Strings SegmentScan

def seek (b : Bool) : Fin 7 := if b then 2 else 1
def outer (b : Bool) : Fin 7 := if b then 4 else 3
def home (b : Bool) : Fin 7 := if b then 6 else 5

def machine : TM 7 where
  start := 0
  transition := fun q s => match q.val,s with
    | 0,.zero => ⟨.running 1,.blank,.left⟩
    | 0,.one => ⟨.running 2,.blank,.left⟩
    | 1,.zero | 1,.one => ⟨.running 1,s,.left⟩
    | 2,.zero | 2,.one => ⟨.running 2,s,.left⟩
    | 1,.mark => ⟨.running 3,.zero,.left⟩
    | 2,.mark => ⟨.running 4,.zero,.left⟩
    | 3,.one => ⟨.running 3,.one,.left⟩
    | 4,.one => ⟨.running 4,.one,.left⟩
    | 3,.mark => ⟨.running 5,.mark,.right⟩
    | 4,.mark => ⟨.running 6,.mark,.right⟩
    | 5,.zero | 5,.one => ⟨.running 5,s,.right⟩
    | 6,.zero | 6,.one => ⟨.running 6,s,.right⟩
    | 5,.blank => ⟨.halted .accept,.zero,.stay⟩
    | 6,.blank => ⟨.halted .accept,.one,.stay⟩
    | _,_ => ⟨.halted .reject,s,.stay⟩

def promotedPrefix (old : Nat) (before : BitString) := PrefixCode.encodeNat old ++ before

def outputTape (before : BitString) (old : Nat) (older source : List Symbol) :=
  fromRight (((promotedPrefix old before).map bitToSymbol).reverse++ .mark::older) source

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j+k) = e := by
  rw [steps_add,h,g]

theorem run (before : BitString) (old : Nat) (b : Bool) (older later : List Symbol) :
    steps machine ⟨.running machine.start,RemoteCounter.layout before 0 old older (bitToSymbol b::later)⟩
      (2*before.length+2*old+5) = ⟨.halted .accept,outputTape before old older (bitToSymbol b::later)⟩ := by
  let tail := before.map bitToSymbol++ .blank::later
  have h0 := step_left machine 0 (bitToSymbol b) .blank (.running (seek b))
    ((before.map bitToSymbol).reverse++ .mark::RemoteCounter.frame 0 old older) later (by cases b <;> rfl)
  have h1 := scan_left machine (seek b) id (before.map bitToSymbol).reverse
    (.mark::RemoteCounter.frame 0 old older) (.blank::later) (by
      intro s hs; obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> cases a <;> rfl)
  simp only [List.length_reverse,List.length_map,List.map_id,List.reverse_reverse] at h1
  have h2 := step_fromLeft machine (seek b) .mark .zero (.running (outer b))
    (RemoteCounter.frame 0 old older) tail (by cases b <;> rfl)
  have h3 := scan_left machine (outer b) id (List.replicate old .one) (.mark::older) (.zero::tail) (by
    intro s hs; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs; cases b <;> rfl)
  simp only [List.map_id,List.reverse_replicate,List.length_replicate] at h3
  have h4 := step_right machine (outer b) .mark .mark (.running (home b)) older
    (List.replicate old .one++ .zero::tail) (by cases b <;> rfl)
  have h5 := scan_right machine (home b) id ((promotedPrefix old before).map bitToSymbol) (.mark::older) (.blank::later) (by
    intro s hs; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hs; cases b <;> cases a <;> rfl)
  simp only [List.map_id,List.length_map] at h5
  have he : (promotedPrefix old before).map bitToSymbol++ .blank::later = List.replicate old .one++ .zero::tail := by
    simp only [promotedPrefix,PrefixCode.encodeNat,List.map_append,List.map_replicate,List.map_cons,
      bitToSymbol,List.append_assoc,List.cons_append,List.nil_append,tail]
  rw [he] at h5
  have h6 : steps machine ⟨.running (home b),fromRight
      (((promotedPrefix old before).map bitToSymbol).reverse++ .mark::older) (.blank::later)⟩ 1 =
      ⟨.halted .accept,outputTape before old older (bitToSymbol b::later)⟩ := by cases b <;> rfl
  have h3' : steps machine ⟨.running (outer b),fromLeft (RemoteCounter.frame 0 old older) (.zero::tail)⟩ old =
      ⟨.running (outer b),fromLeft (.mark::older) (List.replicate old .one++ .zero::tail)⟩ := by
    simpa only [RemoteCounter.frame,List.replicate_zero,List.nil_append] using h3
  have ht := chain (chain (chain (chain (chain (chain (j:=1) h0 h1) (k:=1) h2) h3') (k:=1) h4) h5) h6
  have htime : 1+before.length+1+old+1+(promotedPrefix old before).length+1 = 2*before.length+2*old+5 := by
    simp only [promotedPrefix,List.length_append,PrefixCode.encodeNat_length]; omega
  rw [htime] at ht
  exact ht

/-- The newly exposed field is already the next RemoteCounter layout. -/
theorem next (before : BitString) (old next : Nat) (b : Bool) (older later : List Symbol) :
    steps machine ⟨.running machine.start,
      RemoteCounter.layout before 0 old (RemoteCounter.frame 0 next older) (bitToSymbol b::later)⟩
      (2*before.length+2*old+5) = ⟨.halted .accept,
        RemoteCounter.layout (promotedPrefix old before) 0 next older (bitToSymbol b::later)⟩ :=
  run before old b (RemoteCounter.frame 0 next older) later

end PNP.TM.RemoteCounterPromote
