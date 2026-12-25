import PaperIVTokenMachine1092
namespace ATG.PaperIVToken1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPack1091
-- Local transition constructor qualification disambiguates the packer.
local notation "dgo" => ATG.PaperIVToken1092.go

theorem sweep_bits_r (q : Fin 23) (w : List Bool) (L R : List Symbol)
    (h : ∀ b,decodeMachine.transition q (bitToSymbol b)=dgo q (bitToSymbol b) .right) :
    steps decodeMachine (atRight q L (bits w++R)) w.length =
      atRight q ((bits w).reverse++L) R := by
  have hr : ∀ s∈bits w,decodeMachine.transition q s=⟨.running q,s,.right⟩ := by
    intro s hs
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
    exact h v
  simpa [bits_length] using sweep_right decodeMachine q (bits w) L R hr

theorem sweep_bits_l (q : Fin 23) (w : List Bool) (L R : List Symbol)
    (h : ∀ b,decodeMachine.transition q (bitToSymbol b)=dgo q (bitToSymbol b) .left) :
    steps decodeMachine (atLeft q ((bits w).reverse++L) R) w.length =
      atLeft q L (bits w++R) := by
  have hr : ∀ s∈(bits w).reverse,decodeMachine.transition q s=⟨.running q,s,.left⟩ := by
    intro s hs
    rw [List.mem_reverse] at hs
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
    exact h v
  simpa [bits_length] using sweep_left decodeMachine q (bits w).reverse L R hr

theorem skip_blanks (i : Nat) (L R : List Symbol) :
    steps decodeMachine (atRight qSkip L (blanks i++R)) i=atRight qSkip (blanks i++L) R := by
  have h : ∀ s∈blanks i,decodeMachine.transition qSkip s=⟨.running qSkip,s,.right⟩ := by
    intro s hs
    have he : s=.blank := List.eq_of_mem_replicate hs
    subst s
    rfl
  simpa [blanks_length,blanks_reverse] using sweep_right decodeMachine qSkip (blanks i) L R h

theorem seek_bits (t : Token) (w : List Bool) (L R : List Symbol) :
    steps decodeMachine (atRight (qSeek t) L (bits w++R)) w.length=
      atRight (qSeek t) ((bits w).reverse++L) R := by
  apply sweep_bits_r
  intro b
  cases t <;> cases b <;> rfl

theorem output_scan (t : Token) (out : List Token) (L : List Symbol) :
    steps decodeMachine (atRight (qOut t) L (symbols out)) out.length =
      atRight (qOut t) ((symbols out).reverse++L) [] := by
  have hr : ∀ s∈symbols out,decodeMachine.transition (qOut t) s=⟨.running (qOut t),s,.right⟩ := by
    intro s hs
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
    rw [out_tr,writeOut,if_neg (token_nonblank v)]
    rfl
  simpa [sym_length] using sweep_right decodeMachine (qOut t) (symbols out) L [] hr

theorem return_output_scan (out : List Token) (L R : List Symbol) :
    steps decodeMachine (atLeft qRetOut ((symbols out).reverse++L) R) out.length =
      atLeft qRetOut L (symbols out++R) := by
  have hr : ∀ s∈(symbols out).reverse,decodeMachine.transition qRetOut s=⟨.running qRetOut,s,.left⟩ := by
    intro s hs
    rw [List.mem_reverse] at hs
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
    cases v <;> rfl
  simpa [sym_length] using sweep_left decodeMachine qRetOut (symbols out).reverse L R hr

theorem return_raw_scan (i : Nat) (w : List Bool) (L R : List Symbol) :
    steps decodeMachine (atLeft qRetRaw ((blanks i++bits w).reverse++L) R) (i+w.length) =
      atLeft qRetRaw L (blanks i++bits w++R) := by
  have hr : ∀ s∈(blanks i++bits w).reverse,
      decodeMachine.transition qRetRaw s=⟨.running qRetRaw,s,.left⟩ := by
    intro s hs
    rw [List.mem_reverse,List.mem_append] at hs
    rcases hs with hs|hs
    · have he : s=.blank := List.eq_of_mem_replicate hs
      subst s
      rfl
    · obtain ⟨b,_,rfl⟩:=List.mem_map.mp hs
      cases b <;> rfl
  simpa [blanks_length,bits_length,Nat.add_comm] using sweep_left decodeMachine qRetRaw (blanks i++bits w).reverse L R hr

theorem blank_move_right (q p : Fin 23) (L : List Symbol) (t : Symbol)
    (h : decodeMachine.transition q .blank=dgo p t .right) :
    step decodeMachine (atRight q L [])=atRight p (t::L) [] := by
  simp [atRight,tapeAt,step,Tape.read,h,ATG.PaperIVToken1092.go,applyMove,Tape.write,Tape.moveRight]

theorem blank_move_left (q p : Fin 23) (L : List Symbol) (t : Symbol)
    (h : decodeMachine.transition q .blank=dgo p t .left) :
    step decodeMachine (atRight q L [])=atLeft p L [t] := by
  cases L <;> simp [atRight,tapeAt,atLeft,backTape,step,Tape.read,h,ATG.PaperIVToken1092.go,applyMove,Tape.write,Tape.moveLeft]

theorem start_setup (w : List Bool) :
    steps decodeMachine (initConfig decodeMachine w) 2 =
      atRight qFindEnd [.mark] (bits w) := by
  cases w <;> rfl

theorem finish_setup (w : List Bool) :
    steps decodeMachine (atRight qFindEnd ((bits w).reverse++[.mark]) []) 3 =
      atLeft qBackInit ((bits w).reverse++[.mark]) [.mark,.blank] := by
  simp only [steps_succ,steps_zero]
  rw [blank_move_right _ _ _ _ rfl,blank_move_left _ _ _ _ rfl,
      step_left _ _ _ _ _ _ _ rfl]

theorem setup (w : List Bool) :
    steps decodeMachine (initConfig decodeMachine w) (2*w.length+6) =
      atRight qLoop [] (.mark::(bits w++[.mark,.blank])) := by
  rw [show 2*w.length+6=2+w.length+3+w.length+1 by omega]
  simp only [steps_add,one_step]
  have hs := sweep_bits_r qFindEnd w [.mark] [] (by intro b; cases b <;> rfl)
  rw [List.append_nil] at hs
  rw [start_setup,hs]
  rw [finish_setup,sweep_bits_l qBackInit w [.mark] [.mark,.blank] (by intro b; cases b <;> rfl)]
  change step decodeMachine (atRight qBackInit [] (.mark::(bits w++[.mark,.blank])))=_
  exact stay _ _ _ _ _ _ _ rfl

#print axioms sweep_bits_r
#print axioms sweep_bits_l
#print axioms skip_blanks
#print axioms seek_bits
#print axioms output_scan
#print axioms return_output_scan
#print axioms return_raw_scan
#print axioms blank_move_right
#print axioms blank_move_left
#print axioms start_setup
#print axioms finish_setup
#print axioms setup
end ATG.PaperIVToken1092
