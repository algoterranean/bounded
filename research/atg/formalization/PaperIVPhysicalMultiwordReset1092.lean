import PaperIVPhysicalWordReject1092

namespace ATG.PaperIVPhysical1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPhysical1091

/-- End-of-word native routine. The mark at the cursor is preserved on
nonfinal rows. The width tally resets from all-zero to all-one and a
row-count unit is consumed. On last row, move right of cursor and halt
accept only on the actual final blank (trailing input rejects). -/
def rQ (q : Nat) (h:q<12) : MachineState 12 := .running ⟨q,h⟩

def rowResetTransition (q : Fin 12) (s : Symbol) : Transition 12 :=
  let rej := (⟨.halted .reject,s,.stay⟩ : Transition 12)
  match q.val with
  | 0 => if s=.mark then ⟨rQ 1 (by decide),s,.left⟩ else rej
  | 1 => match s with
    | .zero | .one => ⟨rQ 1 (by decide),s,.left⟩
    | .mark => ⟨rQ 2 (by decide),s,.left⟩
    | _ => rej
  | 2 => match s with
    | .zero => ⟨rQ 2 (by decide),s,.left⟩
    | .mark => ⟨rQ 3 (by decide),s,.left⟩
    | _ => rej
  | 3 => match s with
    | .zero => ⟨rQ 3 (by decide),s,.left⟩
    | .one => ⟨rQ 4 (by decide),.zero,.left⟩
    | _ => rej
  | 4 => match s with
    | .one => ⟨rQ 5 (by decide),s,.right⟩
    | .mark => ⟨rQ 8 (by decide),s,.right⟩
    | _ => rej
  | 5 => match s with
    | .zero => ⟨rQ 5 (by decide),s,.right⟩
    | .mark => ⟨rQ 6 (by decide),s,.right⟩
    | _ => rej
  | 6 => match s with
    | .zero => ⟨rQ 6 (by decide),.one,.right⟩
    | .mark => ⟨rQ 7 (by decide),s,.right⟩
    | _ => rej
  | 7 => match s with
    | .zero | .one => ⟨rQ 7 (by decide),s,.right⟩
    | .mark => ⟨.halted .accept,s,.stay⟩
    | _ => rej
  | 8 => match s with
    | .zero => ⟨rQ 8 (by decide),s,.right⟩
    | .mark => ⟨rQ 9 (by decide),s,.right⟩
    | _ => rej
  | 9 => match s with
    | .zero => ⟨rQ 9 (by decide),s,.right⟩
    | .mark => ⟨rQ 10 (by decide),s,.right⟩
    | _ => rej
  | 10 => match s with
    | .zero | .one => ⟨rQ 10 (by decide),s,.right⟩
    | .mark => ⟨rQ 11 (by decide),s,.right⟩
    | _ => rej
  | 11 => if s=.blank then ⟨.halted .accept,s,.stay⟩ else rej
  | _ => rej

def rowReset : TM 12 := ⟨rowResetTransition,0⟩

def rrL (q : Fin 12) (L R : List Symbol) : Config 12 :=
  ⟨.running q,backTape L R⟩

def rrR (q : Fin 12) (L R : List Symbol) : Config 12 :=
  ⟨.running q,tapeAt L R⟩

def countLeft (L : List Symbol) (n j : Nat) : List Symbol :=
  List.replicate j .zero++List.replicate n .one++ .mark::L

def rrStart (L : List Symbol) (n j k : Nat) (taken rest : List Bool) : Config 12 :=
  ⟨.running rowReset.start,(wordCursor (countLeft L n j) 0 k taken rest).tape⟩

theorem rr_stepL (q q' : Fin 12) (s z : Symbol) (L R : List Symbol)
    (h:rowResetTransition q s=⟨.running q',z,.left⟩) :
    step rowReset (rrL q (s::L) R)=rrL q' L (z::R) := by
  change (⟨(rowResetTransition q s).nextState,applyMove ((⟨L,s,R⟩ : Tape).write
    (rowResetTransition q s).write) (rowResetTransition q s).move⟩ : Config 12)=_
  rw [h]; cases L <;> rfl

theorem rr_stepR (q q' : Fin 12) (s z : Symbol) (L R : List Symbol)
    (h:rowResetTransition q s=⟨.running q',z,.right⟩) :
    step rowReset (rrR q L (s::R))=rrR q' (z::L) R := by
  change (⟨(rowResetTransition q s).nextState,applyMove ((⟨L,s,R⟩ : Tape).write
    (rowResetTransition q s).write) (rowResetTransition q s).move⟩ : Config 12)=_
  rw [h]; cases R <;> rfl

theorem rr_turnR (q q' : Fin 12) (s z : Symbol) (L R : List Symbol)
    (h:rowResetTransition q s=⟨.running q',z,.right⟩) :
    step rowReset (rrL q (s::L) R)=rrR q' (z::L) R := rr_stepR _ _ _ _ _ _ h

theorem rr_walkL (q : Fin 12) (xs L R : List Symbol)
    (h:∀ s∈xs,rowResetTransition q s=⟨.running q,s,.left⟩) :
    steps rowReset (rrL q (xs++L) R) xs.length=rrL q L (xs.reverse++R) := by
  induction xs generalizing R with
  | nil => simp
  | cons s xs ih =>
    simp only [List.cons_append,List.length_cons,List.reverse_cons]
    rw [show xs.length+1=1+xs.length by omega,steps_add rowReset _ 1 xs.length]
    change steps rowReset (step rowReset (rrL q (s::(xs++L)) R)) xs.length=_
    rw [rr_stepL q q s s _ _ (h s (by simp)),ih (s::R) (by intro v hv; exact h v (by simp [hv]))]
    simp [List.append_assoc]

theorem rr_walkR (q : Fin 12) (xs L R : List Symbol) (f : Symbol → Symbol)
    (h:∀ s∈xs,rowResetTransition q s=⟨.running q,f s,.right⟩) :
    steps rowReset (rrR q L (xs++R)) xs.length=rrR q ((xs.map f).reverse++L) R := by
  induction xs generalizing L with
  | nil => simp
  | cons s xs ih =>
    simp only [List.cons_append,List.length_cons,List.map_cons,List.reverse_cons]
    rw [show xs.length+1=1+xs.length by omega,steps_add rowReset _ 1 xs.length]
    change steps rowReset (step rowReset (rrR q L (s::(xs++R)))) xs.length=_
    rw [rr_stepR q q s (f s) _ _ (h s (by simp)),ih (f s::L) (by intro v hv; exact h v (by simp [hv]))]
    simp [List.append_assoc]

#print axioms rr_stepL
#print axioms rr_stepR
#print axioms rr_walkL
#print axioms rr_walkR
end ATG.PaperIVPhysical1092
