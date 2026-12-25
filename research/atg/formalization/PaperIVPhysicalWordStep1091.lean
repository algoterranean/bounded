import PaperIVPhysicalWord1091
namespace ATG.PaperIVPhysical1091
open PNP.TM ATG.PaperIVPhysical1090

theorem w_stepL (q q' : Fin 10) (s z : Symbol) (L R : List Symbol)
    (h:wordTransition q s=⟨.running q',z,.left⟩) :
    step wordMachine (wLeft q (s::L) R)=wLeft q' L (z::R) := by
  change (⟨(wordTransition q s).nextState,applyMove ((⟨L,s,R⟩ : Tape).write
    (wordTransition q s).write) (wordTransition q s).move⟩ : Config 10)=_
  rw [h]
  cases L <;> rfl

theorem w_stepR (q q' : Fin 10) (s z : Symbol) (L R : List Symbol)
    (h:wordTransition q s=⟨.running q',z,.right⟩) :
    step wordMachine (wRight q L (s::R))=wRight q' (z::L) R := by
  change (⟨(wordTransition q s).nextState,applyMove ((⟨L,s,R⟩ : Tape).write
    (wordTransition q s).write) (wordTransition q s).move⟩ : Config 10)=_
  rw [h]
  cases R <;> rfl

theorem w_turnR (q q' : Fin 10) (s z : Symbol) (L R : List Symbol)
    (h:wordTransition q s=⟨.running q',z,.right⟩) :
    step wordMachine (wLeft q (s::L) R)=wRight q' (z::L) R := by
  exact w_stepR _ _ _ _ _ _ h

theorem w_turnL (q q' : Fin 10) (s z : Symbol) (L R : List Symbol)
    (h:wordTransition q s=⟨.running q',z,.left⟩) :
    step wordMachine (wRight q L (s::R))=wLeft q' L (z::R) := by
  exact w_stepL _ _ _ _ _ _ h

theorem zeros_comm (j : Nat) (L : List Symbol) :
    List.replicate j Symbol.zero++Symbol.zero::L =
      Symbol.zero::(List.replicate j Symbol.zero++L) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and]; exact ih

theorem w_left_zeros (L R : List Symbol) (j : Nat) :
    steps wordMachine (wLeft 2 (List.replicate j .zero++L) R) j=
      wLeft 2 L (List.replicate j .zero++R) := by
  induction j generalizing R with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,show j+1=1+j by omega,
      steps_add wordMachine _ 1 j]
    change steps wordMachine (step wordMachine (wLeft 2 (.zero::(List.replicate j .zero++L)) R)) j=_
    rw [w_stepL 2 2 .zero .zero _ _ rfl,ih]
    congr 1
    exact zeros_comm j R

theorem w_right_zeros3 (L R : List Symbol) (j : Nat) :
    steps wordMachine (wRight 3 L (List.replicate j .zero++R)) j=
      wRight 3 (List.replicate j .zero++L) R := by
  induction j generalizing L with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,show j+1=1+j by omega,
      steps_add wordMachine _ 1 j]
    change steps wordMachine (step wordMachine (wRight 3 L (.zero::(List.replicate j .zero++R)))) j=_
    rw [w_stepR 3 3 .zero .zero _ _ rfl,ih]
    congr 1
    exact zeros_comm j L

/-- Exactly one debit of the width tally and one bit-preserving cursor
move; transition count is quadratic-loop-ready. No data-value decoding
occurs and all untouched payload cells remain unchanged. -/
theorem word_debit (L : List Symbol) (n j : Nat) (taken rest : List Bool) (b : Bool) :
    steps wordMachine (wordCursor L (n+1) j taken (b::rest))
      (2*taken.length+2*j+7)=wordCursor L n (j+1) (taken++[b]) rest := by
  let tail := List.replicate n Symbol.one++Symbol.mark::L
  let left := List.replicate j Symbol.zero++Symbol.one::tail
  let right := Symbol.mark::bitToSymbol b::rest.map bitToSymbol
  have hstart : wordCursor L (n+1) j taken (b::rest) =
      wLeft 0 (.mark::(taken.reverse.map bitToSymbol++ .mark::left)) (bitToSymbol b::rest.map bitToSymbol) := by
    simp [wordCursor,wLeft,backTape,left,tail,List.replicate_succ,List.append_assoc]
    rfl
  have h1 : steps wordMachine (wordCursor L (n+1) j taken (b::rest)) 1 =
      wLeft 1 (taken.reverse.map bitToSymbol++ .mark::left) right := by
    rw [hstart]
    exact w_stepL 0 1 .mark .mark _ _ rfl
  have h2 := w_left_bits 1 (.mark::left) right taken.reverse (by intro b; cases b <;> rfl)
  simp only [List.length_reverse,List.map_reverse,List.reverse_reverse] at h2
  have h3 := w_stepL 1 2 .mark .mark left (taken.map bitToSymbol++right) rfl
  have h4 := w_left_zeros (Symbol.one::tail) (.mark::(taken.map bitToSymbol++right)) j
  have h5 := w_turnR 2 3 .one .zero tail (List.replicate j .zero++ .mark::(taken.map bitToSymbol++right)) rfl
  have h6 := w_right_zeros3 (Symbol.zero::tail) (.mark::(taken.map bitToSymbol++right)) j
  have h7 := w_stepR 3 4 .mark .mark (List.replicate j Symbol.zero++Symbol.zero::tail) (taken.map bitToSymbol++right) rfl
  have h8 := w_right_bits 4 (.mark::(List.replicate j Symbol.zero++Symbol.zero::tail)) right taken (by intro b; cases b <;> rfl)
  rw [←List.map_reverse] at h8
  have h9 := w_stepR 4 5 .mark .mark (taken.reverse.map bitToSymbol++ .mark::(List.replicate j Symbol.zero++Symbol.zero::tail)) (bitToSymbol b::rest.map bitToSymbol) rfl
  have h10 : steps wordMachine (wRight 5 (.mark::(taken.reverse.map bitToSymbol++ .mark::(List.replicate j Symbol.zero++Symbol.zero::tail))) (bitToSymbol b::rest.map bitToSymbol)) 2 =
      wordCursor L n (j+1) (taken++[b]) rest := by
    rw [show (2:Nat)=1+1 by decide,steps_add wordMachine _ 1 1]
    simp only [steps_succ,steps_zero]
    cases b
    · change step wordMachine (step wordMachine (wRight 5 _ (.zero::rest.map bitToSymbol))) = _
      rw [w_turnL 5 6 .zero .mark _ _ rfl,w_turnR 6 0 .mark .zero _ _ rfl]
      simp [wordCursor,wRight,tapeAt,tail,List.reverse_append,List.replicate_succ',List.append_assoc,wordMachine,bitToSymbol]
    · change step wordMachine (step wordMachine (wRight 5 _ (.one::rest.map bitToSymbol))) = _
      rw [w_turnL 5 7 .one .mark _ _ rfl,w_turnR 7 0 .mark .one _ _ rfl]
      simp [wordCursor,wRight,tapeAt,tail,List.reverse_append,List.replicate_succ',List.append_assoc,wordMachine,bitToSymbol]

  rw [show 2*taken.length+2*j+7=(1+taken.length+1+j+1+j+1+taken.length+1)+2 by omega,
    steps_add wordMachine _ (1+taken.length+1+j+1+j+1+taken.length+1) 2,
    steps_add wordMachine _ (1+taken.length+1+j+1+j+1+taken.length) 1,
    steps_add wordMachine _ (1+taken.length+1+j+1+j+1) taken.length,
    steps_add wordMachine _ (1+taken.length+1+j+1+j) 1,
    steps_add wordMachine _ (1+taken.length+1+j+1) j,
    steps_add wordMachine _ (1+taken.length+1+j) 1,
    steps_add wordMachine _ (1+taken.length+1) j,
    steps_add wordMachine _ (1+taken.length) 1,
    steps_add wordMachine _ 1 taken.length,h1]
  rw [← List.map_reverse] at h2
  rw [h2]
  simp only [steps_succ,steps_zero]
  rw [h3,h4,h5,h6,h7,h8,h9]
  simpa only [steps_succ,steps_zero] using h10

#print axioms w_stepL
#print axioms w_stepR
#print axioms w_left_zeros
#print axioms w_right_zeros3
#print axioms word_debit
end ATG.PaperIVPhysical1091
