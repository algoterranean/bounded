import RecordSound2561
import RawWidth2561
namespace EFNative2545

theorem factored_sound {raw proof ans cs n}
    (hr : parseRaw raw=some (cs,n))
    (h : checkFactored raw proof=some ans)
    (v : Nat→Bool) : ¬SatCNF v (cs.toList.map Array.toList) := by
  unfold checkFactored at h
  split at h
  · contradiction
  · obtain ⟨⟨A,r⟩,hA,h⟩:=Option.bind_eq_some_iff.mp h
    obtain ⟨⟨C,n'⟩,hraw,h⟩:=Option.bind_eq_some_iff.mp h
    rw [hr] at hraw
    simp at hraw
    obtain ⟨rfl,rfl⟩:=hraw
    obtain ⟨tgt,htgt,h⟩:=Option.bind_eq_some_iff.mp h
    obtain ⟨⟨count,c⟩,hcount,h⟩:=Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · contradiction
    · obtain ⟨s,hs,h⟩:=Option.bind_eq_some_iff.mp h
      obtain ⟨fs,hfs⟩:=readArena_verified hA
      have hi : lineInv n fs (⟨none,c,0,#[],n,0⟩ : LoopState) :=
        ⟨rfl,[],Derives.empty,lines_empty fs⟩
      obtain ⟨hf,db,hD,hL⟩:=recordLoop_ok hfs hi hs
      obtain ⟨flag,c',exts,ls,n'',total⟩:=s
      change flag=none at hf
      subst flag
      dsimp only at h
      obtain ⟨⟨endline,tailC⟩,hend,h⟩:=Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · contradiction
      · rename_i hn
        have hlast:ls[endline]?=some tgt := by
          simpa using (by simpa using hn : tailC.i+1=proof.size ∧ ls[endline]?=some tgt).2
        exact native_terminal_sound hfs hL hD htgt hlast (actual_raw_width hr) v

#print axioms factored_sound
end EFNative2545
