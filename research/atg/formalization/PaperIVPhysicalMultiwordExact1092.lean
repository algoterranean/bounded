import PaperIVPhysicalMultiwordReset1092
namespace ATG.PaperIVPhysical1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPhysical1091

theorem rr_walkZerosL (q : Fin 12) (n : Nat) (L R : List Symbol)
    (h:rowResetTransition q .zero=⟨.running q,.zero,.left⟩) :
    steps rowReset (rrL q (List.replicate n .zero++L) R) n=
      rrL q L (List.replicate n .zero++R) := by
  have he := rr_walkL q (List.replicate n .zero) L R (by
    intro s hs; have hh := List.eq_of_mem_replicate hs; subst s; exact h)
  simpa using he

theorem rr_walkZerosR (q : Fin 12) (n : Nat) (L R : List Symbol) (z : Symbol)
    (h:rowResetTransition q .zero=⟨.running q,z,.right⟩) :
    steps rowReset (rrR q L (List.replicate n .zero++R)) n=
      rrR q (List.replicate n z++L) R := by
  have he := rr_walkR q (List.replicate n .zero) L R (fun _=>z) (by
    intro s hs; have hh := List.eq_of_mem_replicate hs; subst s; exact h)
  simpa using he

theorem rr_walkBitsL (q : Fin 12) (xs : List Bool) (L R : List Symbol)
    (h:∀ b, rowResetTransition q (bitToSymbol b)=⟨.running q,bitToSymbol b,.left⟩) :
    steps rowReset (rrL q (xs.map bitToSymbol++L) R) xs.length=
      rrL q L (xs.reverse.map bitToSymbol++R) := by
  have he := rr_walkL q (xs.map bitToSymbol) L R (by
    intro s hs; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs; exact h b)
  simpa only [List.length_map,List.map_reverse] using he

theorem rr_walkBitsR (q : Fin 12) (xs : List Bool) (L R : List Symbol)
    (h:∀ b, rowResetTransition q (bitToSymbol b)=⟨.running q,bitToSymbol b,.right⟩) :
    steps rowReset (rrR q L (xs.map bitToSymbol++R)) xs.length=
      rrR q (xs.reverse.map bitToSymbol++L) R := by
  have he := rr_walkR q (xs.map bitToSymbol) L R id (by
    intro s hs; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs; exact h b)
  simpa only [List.length_map,List.map_id_fun,List.map_reverse] using he

def rrMid (L : List Symbol) (n j k : Nat) (taken rest : List Bool) : Config 12 :=
  rrL 4 (List.replicate n .one++ .mark::L)
    (.zero::(List.replicate j .zero++ .mark::(List.replicate k .zero++ .mark::(taken.map bitToSymbol++ .mark::rest.map bitToSymbol))))

/-- The physical count debit, following the completed word. -/
theorem rr_mid_exact (L : List Symbol) (n j k : Nat) (taken rest : List Bool) :
    steps rowReset (rrStart L (n+1) j k taken rest) (taken.length+k+j+4)=
      rrMid L n j k taken rest := by
  let tail := List.replicate n Symbol.one++Symbol.mark::L
  let count := List.replicate j Symbol.zero++Symbol.one::tail
  let width := List.replicate k Symbol.zero++Symbol.mark::count
  let right := Symbol.mark::rest.map bitToSymbol
  have hs : rrStart L (n+1) j k taken rest =
      rrL 0 (.mark::(taken.reverse.map bitToSymbol++ .mark::width)) (rest.map bitToSymbol) := by
    simp [rrStart,wordCursor,countLeft,tail,count,width,rrL,backTape,List.replicate_succ,List.append_assoc]; rfl
  have h1 : steps rowReset (rrStart L (n+1) j k taken rest) 1=
      rrL 1 (taken.reverse.map bitToSymbol++ .mark::width) right := by
    rw [hs]; exact rr_stepL 0 1 .mark .mark _ _ rfl
  have h2 := rr_walkBitsL 1 taken.reverse (.mark::width) right (by intro b; cases b <;> rfl)
  simp only [List.length_reverse,List.reverse_reverse] at h2
  have h3 := rr_stepL 1 2 .mark .mark width (taken.map bitToSymbol++right) rfl
  have h4 := rr_walkZerosL 2 k (.mark::count) (.mark::(taken.map bitToSymbol++right)) rfl
  have h5 := rr_stepL 2 3 .mark .mark count (List.replicate k .zero++ .mark::(taken.map bitToSymbol++right)) rfl
  have h6 := rr_walkZerosL 3 j (.one::tail) (.mark::(List.replicate k .zero++ .mark::(taken.map bitToSymbol++right))) rfl
  have h7 := rr_stepL 3 4 .one .zero tail
     (List.replicate j .zero++ .mark::(List.replicate k .zero++ .mark::(taken.map bitToSymbol++right))) rfl
  rw [show taken.length+k+j+4=(1+taken.length+1+k+1+j)+1 by omega,
    steps_add rowReset _ (1+taken.length+1+k+1+j) 1,
    steps_add rowReset _ (1+taken.length+1+k+1) j,
    steps_add rowReset _ (1+taken.length+1+k) 1,
    steps_add rowReset _ (1+taken.length+1) k,
    steps_add rowReset _ (1+taken.length) 1,
    steps_add rowReset _ 1 taken.length,h1,h2]
  simp only [steps_succ,steps_zero]
  rw [h3,h4,h5,h6,h7]; rfl

/-- A nonlast row: the original actual width tally is fully reset, the
remaining row count has decreased once, and the cursor resumes on
the unchanged payload with no recoding or tape rebuild. -/
theorem rr_continue (L : List Symbol) (n j k : Nat) (taken rest : List Bool) :
    steps rowReset (rrMid L (n+1) j k taken rest) (taken.length+k+j+5)=
      ⟨.halted .accept,(wordCursor (countLeft L (n+1) (j+1)) k 0 taken rest).tape⟩ := by
  let tail := List.replicate n Symbol.one++Symbol.mark::L
  let width := List.replicate k Symbol.zero++ .mark::(taken.map bitToSymbol++ .mark::rest.map bitToSymbol)
  let count := List.replicate (j+1) Symbol.zero++Symbol.one::tail
  have hs : rrMid L (n+1) j k taken rest=rrL 4 (.one::tail)
      (List.replicate (j+1) .zero++ .mark::width) := by
    simp [rrMid,tail,width,List.replicate_succ]
  have h1 : steps rowReset (rrMid L (n+1) j k taken rest) 1=
      rrR 5 (.one::tail) (List.replicate (j+1) .zero++ .mark::width) := by
    rw [hs]; exact rr_turnR 4 5 .one .one _ _ rfl
  have h2 := rr_walkZerosR 5 (j+1) (.one::tail) (.mark::width) .zero rfl
  have h3 := rr_stepR 5 6 .mark .mark count width rfl
  have h4 := rr_walkZerosR 6 k (.mark::count) (.mark::(taken.map bitToSymbol++ .mark::rest.map bitToSymbol)) .one rfl
  have h5 := rr_stepR 6 7 .mark .mark (List.replicate k .one++ .mark::count)
    (taken.map bitToSymbol++ .mark::rest.map bitToSymbol) rfl
  have h6 := rr_walkBitsR 7 taken (.mark::(List.replicate k .one++ .mark::count)) (.mark::rest.map bitToSymbol)
    (by intro b; cases b <;> rfl)
  rw [show taken.length+k+j+5=(1+(j+1)+1+k+1+taken.length)+1 by omega,
    steps_add rowReset _ (1+(j+1)+1+k+1+taken.length) 1,
    steps_add rowReset _ (1+(j+1)+1+k+1) taken.length,
    steps_add rowReset _ (1+(j+1)+1+k) 1,
    steps_add rowReset _ (1+(j+1)+1) k,
    steps_add rowReset _ (1+(j+1)) 1,
    steps_add rowReset _ 1 (j+1),h1,h2]
  simp only [steps_succ,steps_zero]
  change step rowReset (steps rowReset (step rowReset (steps rowReset (step rowReset (rrR 5 count (.mark::width))) k)) taken.length) = _
  rw [h3,h4,h5,h6]
  simp [wordCursor,countLeft,tail,count,rrR,tapeAt,List.replicate_succ,List.append_assoc]; rfl

theorem rr_continue_full (L : List Symbol) (n j k : Nat) (taken rest : List Bool) :
    steps rowReset (rrStart L (n+2) j k taken rest) (2*taken.length+2*k+2*j+9)=
      ⟨.halted .accept,(wordCursor (countLeft L (n+1) (j+1)) k 0 taken rest).tape⟩ := by
  rw [show 2*taken.length+2*k+2*j+9=(taken.length+k+j+4)+(taken.length+k+j+5) by omega,
    steps_add,rr_mid_exact L (n+1) j k taken rest,rr_continue]

#print axioms rr_mid_exact
#print axioms rr_continue
#print axioms rr_continue_full
end ATG.PaperIVPhysical1092
