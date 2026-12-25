import PaperIIPCMFlagsFull
namespace ATG.PaperII.PCMFlagsExact
open PaperI.Native PCMKernelClosure ConePack PCMFlagsFull

theorem all_encoded (ls : List Word) :
    allTrue (encode ls)=true ↔ ∀ a∈ls,a=[true] :=by
  unfold allTrue
  rw [decode_complete,tally_encoded]
  simp only [Option.isSome_some,Bool.true_and,beq_iff_eq]
  have h:PCMListCountFull.listLength (encode ls)=List.replicate ls.length true:=by
    simp [PCMListCountFull.listLength,decode_complete]
  rw [h,countTrue]
  constructor
  · intro he a ha
    have hlen:(ls.filter fun w=>w==[true]).length=ls.length:=by
      simpa using congrArg List.length he
    have hw:=List.length_filter_eq_length_iff.mp hlen a ha
    exact beq_iff_eq.mp hw
  · intro he
    have hlen:(ls.filter fun w=>w==[true]).length=ls.length:=
      List.length_filter_eq_length_iff.mpr (fun a ha=>beq_iff_eq.mpr (he a ha))
    rw [hlen]

theorem any_encoded (ls : List Word) :
    anyTrue (encode ls)=true ↔ [true]∈ls :=by
  rw [anyTrue,tally_encoded,countTrue]
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
  constructor
  · intro he
    have hlen:0<(ls.filter fun w=>w==[true]).length:=by
      by_contra hn
      have hzero:(ls.filter fun w=>w==[true]).length=0:=by omega
      simp [hzero] at he
    obtain ⟨a,ha⟩:=List.length_pos_iff_exists_mem.mp hlen
    have hh:=List.mem_filter.mp ha
    have e:a=[true]:=beq_iff_eq.mp hh.2
    simpa [e] using hh.1
  · intro h he
    have hmem:[true]∈ls.filter (fun w=>w==[true]):=by simp [h]
    have hlen:0<(ls.filter fun w=>w==[true]).length:=List.length_pos_of_mem hmem
    have hzero:(ls.filter fun w=>w==[true]).length=0:=by
      simpa only [List.length_replicate,List.length_nil] using congrArg List.length he
    omega

theorem all_exact (w : Word) : allTrue w=true ↔ ∃ ls,ConePack.decode w=some ls ∧ ∀ a∈ls,a=[true] :=by
  cases he:decode w with
  | none=>simp [he,allTrue]
  | some ls=>
    have hw:=decode_sound w ls he
    rw [←hw]
    simp [decode_complete,all_encoded]

theorem any_exact (w : Word) : anyTrue w=true ↔ [true]∈((decode w).getD []) :=by
  cases he:decode w with
  | none=>simp [he,anyTrue,tally,countTrue]
  | some ls=>
    have hw:=decode_sound w ls he
    rw [←hw]
    simp [decode_complete,any_encoded]

#print axioms all_exact
#print axioms any_exact
end ATG.PaperII.PCMFlagsExact
