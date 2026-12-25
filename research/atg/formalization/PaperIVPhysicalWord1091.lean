import PaperIVPhysicalReset1090
namespace ATG.PaperIVPhysical1091
open PNP.TM ATG.PaperIVPhysical1090

/-- Marker-anchored word-take loop. Layout:
left prefix, mark, untaken unary 1s, consumed tally 0s, mark,
already-taken binary payload, cursor mark, remaining raw payload.
The cursor swaps with one payload bit on each debit. The actual bits
are retained, not replaced by a semantic value. -/
def wordQ (i : Nat) (h:i<10) : MachineState 10 := .running ⟨i,h⟩
def wordRej (s : Symbol) : Transition 10 := ⟨.halted .reject,s,.stay⟩
def wordTransition (q : Fin 10) (s : Symbol) : Transition 10 :=
  match q.val with
  | 0 => if s=.mark then ⟨wordQ 1 (by decide),s,.left⟩ else wordRej s
  | 1 => match s with
    | .zero | .one => ⟨wordQ 1 (by decide),s,.left⟩
    | .mark => ⟨wordQ 2 (by decide),s,.left⟩
    | _ => wordRej s
  | 2 => match s with
    | .zero => ⟨wordQ 2 (by decide),s,.left⟩
    | .one => ⟨wordQ 3 (by decide),.zero,.right⟩
    | .mark => ⟨wordQ 8 (by decide),s,.right⟩
    | _ => wordRej s
  | 3 => match s with
    | .zero => ⟨wordQ 3 (by decide),s,.right⟩
    | .mark => ⟨wordQ 4 (by decide),s,.right⟩
    | _ => wordRej s
  | 4 => match s with
    | .zero | .one => ⟨wordQ 4 (by decide),s,.right⟩
    | .mark => ⟨wordQ 5 (by decide),s,.right⟩
    | _ => wordRej s
  | 5 => match s with
    | .zero => ⟨wordQ 6 (by decide),.mark,.left⟩
    | .one => ⟨wordQ 7 (by decide),.mark,.left⟩
    | _ => wordRej s
  | 6 => if s=.mark then ⟨wordQ 0 (by decide),.zero,.right⟩ else wordRej s
  | 7 => if s=.mark then ⟨wordQ 0 (by decide),.one,.right⟩ else wordRej s
  | 8 => match s with
    | .zero => ⟨wordQ 8 (by decide),s,.right⟩
    | .mark => ⟨wordQ 9 (by decide),s,.right⟩
    | _ => wordRej s
  | 9 => match s with
    | .zero | .one => ⟨wordQ 9 (by decide),s,.right⟩
    | .mark => ⟨.halted .accept,s,.stay⟩
    | _ => wordRej s
  | _ => wordRej s

def wordMachine : TM 10 := ⟨wordTransition,0⟩

def wLeft (q : Fin 10) (L R : List Symbol) : Config 10 :=
  ⟨.running q,backTape L R⟩

def wRight (q : Fin 10) (L R : List Symbol) : Config 10 :=
  ⟨.running q,tapeAt L R⟩

def wordCursor (L : List Symbol) (n j : Nat) (taken rest : List Bool) : Config 10 :=
  ⟨.running wordMachine.start,
    ⟨taken.reverse.map bitToSymbol ++ .mark :: List.replicate j .zero ++
      List.replicate n .one ++ .mark :: L,
      .mark,rest.map bitToSymbol⟩⟩

theorem w_left_bits (q : Fin 10) (L R : List Symbol) (xs : List Bool)
    (h : ∀ b, wordTransition q (bitToSymbol b)=⟨.running q,bitToSymbol b,.left⟩) :
    steps wordMachine (wLeft q (xs.map bitToSymbol++L) R) xs.length=
      wLeft q L ((xs.map bitToSymbol).reverse++R) := by
  induction xs generalizing R with
  | nil => simp
  | cons b xs ih =>
    simp only [List.map_cons,List.cons_append,List.length_cons,List.reverse_cons]
    rw [show xs.length+1=1+xs.length by omega,steps_add wordMachine _ 1 xs.length]
    change steps wordMachine (step wordMachine (wLeft q (bitToSymbol b::(xs.map bitToSymbol++L)) R)) xs.length=_
    have he : step wordMachine (wLeft q (bitToSymbol b::(xs.map bitToSymbol++L)) R)=
        wLeft q (xs.map bitToSymbol++L) (bitToSymbol b::R) := by
      change (⟨(wordTransition q (bitToSymbol b)).nextState,
        applyMove ((⟨xs.map bitToSymbol++L,bitToSymbol b,R⟩ : Tape).write (wordTransition q (bitToSymbol b)).write)
          (wordTransition q (bitToSymbol b)).move⟩ : Config 10)=_
      rw [h b]
      cases xs <;> cases L <;> cases b <;> rfl
    rw [he,ih]
    simp [List.append_assoc]

theorem w_right_bits (q : Fin 10) (L R : List Symbol) (xs : List Bool)
    (h : ∀ b, wordTransition q (bitToSymbol b)=⟨.running q,bitToSymbol b,.right⟩) :
    steps wordMachine (wRight q L (xs.map bitToSymbol++R)) xs.length=
      wRight q ((xs.map bitToSymbol).reverse++L) R := by
  induction xs generalizing L with
  | nil => simp
  | cons b xs ih =>
    simp only [List.map_cons,List.cons_append,List.length_cons,List.reverse_cons]
    rw [show xs.length+1=1+xs.length by omega,steps_add wordMachine _ 1 xs.length]
    change steps wordMachine (step wordMachine (wRight q L (bitToSymbol b::(xs.map bitToSymbol++R)))) xs.length=_
    have he : step wordMachine (wRight q L (bitToSymbol b::(xs.map bitToSymbol++R)))=
        wRight q (bitToSymbol b::L) (xs.map bitToSymbol++R) := by
      change (⟨(wordTransition q (bitToSymbol b)).nextState,
        applyMove ((⟨L,bitToSymbol b,xs.map bitToSymbol++R⟩ : Tape).write
          (wordTransition q (bitToSymbol b)).write) (wordTransition q (bitToSymbol b)).move⟩ : Config 10)=_
      rw [h b]
      cases xs <;> cases R <;> cases b <;> rfl
    rw [he,ih]
    simp [List.append_assoc]

#print axioms w_left_bits
#print axioms w_right_bits
end ATG.PaperIVPhysical1091
