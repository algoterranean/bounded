import PaperIVPhysicalMultiwordExact1092
namespace ATG.PaperIVPhysical1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPhysical1091

def lastTape (L : List Symbol) (j k : Nat) (taken rest : List Bool) : Tape :=
  tapeAt (.mark::(taken.reverse.map bitToSymbol++ .mark::(List.replicate k .zero++
    .mark::countLeft L 0 (j+1)))) (rest.map bitToSymbol)

/-- Final row, exact tape and accept/reject state on all actual
remaining binary tails, rejecting trailing bits. -/
theorem rr_last (L : List Symbol) (j k : Nat) (taken rest : List Bool) :
    steps rowReset (rrMid L 0 j k taken rest) (taken.length+k+j+6)=
      ⟨.halted (if rest.isEmpty then .accept else .reject),lastTape L j k taken rest⟩ := by
  let tail := Symbol.mark::L
  let width := List.replicate k Symbol.zero++ .mark::(taken.map bitToSymbol++ .mark::rest.map bitToSymbol)
  let count := List.replicate (j+1) Symbol.zero++tail
  have hs : rrMid L 0 j k taken rest=rrL 4 tail (List.replicate (j+1) .zero++ .mark::width) := by
    simp [rrMid,tail,width,List.replicate_succ]
  have h1 : steps rowReset (rrMid L 0 j k taken rest) 1=
      rrR 8 tail (List.replicate (j+1) .zero++ .mark::width) := by
    rw [hs]; exact rr_turnR 4 8 .mark .mark L _ rfl
  have h2 := rr_walkZerosR 8 (j+1) tail (.mark::width) .zero rfl
  have h3 := rr_stepR 8 9 .mark .mark count width rfl
  have h4 := rr_walkZerosR 9 k (.mark::count) (.mark::(taken.map bitToSymbol++ .mark::rest.map bitToSymbol)) .zero rfl
  have h5 := rr_stepR 9 10 .mark .mark (List.replicate k .zero++ .mark::count)
    (taken.map bitToSymbol++ .mark::rest.map bitToSymbol) rfl
  have h6 := rr_walkBitsR 10 taken (.mark::(List.replicate k .zero++ .mark::count)) (.mark::rest.map bitToSymbol)
    (by intro b; cases b <;> rfl)
  have h7 := rr_stepR 10 11 .mark .mark (taken.reverse.map bitToSymbol++ .mark::(List.replicate k .zero++ .mark::count)) (rest.map bitToSymbol) rfl
  rw [show taken.length+k+j+6=(1+(j+1)+1+k+1+taken.length+1)+1 by omega,
    steps_add rowReset _ (1+(j+1)+1+k+1+taken.length+1) 1,
    steps_add rowReset _ (1+(j+1)+1+k+1+taken.length) 1,
    steps_add rowReset _ (1+(j+1)+1+k+1) taken.length,
    steps_add rowReset _ (1+(j+1)+1+k) 1,
    steps_add rowReset _ (1+(j+1)+1) k,
    steps_add rowReset _ (1+(j+1)) 1,
    steps_add rowReset _ 1 (j+1),h1,h2]
  simp only [steps_succ,steps_zero]
  change step rowReset (step rowReset (steps rowReset (step rowReset (steps rowReset (step rowReset (rrR 8 count (.mark::width))) k)) taken.length)) = _
  rw [h3,h4,h5,h6,h7]
  simp [lastTape,countLeft,tail,count,rrR]
  cases rest with
  | nil => rfl
  | cons b bs => cases b <;> rfl

theorem rr_last_full (L : List Symbol) (j k : Nat) (taken rest : List Bool) :
    steps rowReset (rrStart L 1 j k taken rest) (2*taken.length+2*k+2*j+10)=
      ⟨.halted (if rest.isEmpty then .accept else .reject),lastTape L j k taken rest⟩ := by
  rw [show 2*taken.length+2*k+2*j+10=(taken.length+k+j+4)+(taken.length+k+j+6) by omega,
    steps_add,rr_mid_exact L 0 j k taken rest,rr_last]

#print axioms rr_last
#print axioms rr_last_full
end ATG.PaperIVPhysical1092
