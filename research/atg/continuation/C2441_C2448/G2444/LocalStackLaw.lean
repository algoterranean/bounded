import RowQuery
namespace G2444
open ATG.C2438 PNP.TM PNP.Strings
noncomputable section

def atSlot (s : List Symbol) (i : Nat) : Symbol := s[i]?.getD .blank

theorem atSlot_cons_zero (s : List Symbol) (a : Symbol) :
 atSlot (a::s) 0=a := rfl
theorem atSlot_cons_succ (s : List Symbol) (a : Symbol) (i : Nat) :
 atSlot (a::s) (i+1)=atSlot s i := rfl
theorem atSlot_drop (s : List Symbol) (i : Nat) :
 atSlot (s.drop 1) i=atSlot s (i+1) := by
 cases s <;>rfl
theorem atSlot_head (s : List Symbol) : atSlot s 0=s.headD .blank := by
 cases s <;>rfl

/-- A stack cell in the next relative zipper row is determined by the
old target slot, its adjacent source slot, and the finite transition's
written symbol. Boundary zero of a pushed stack is that symbol; missing
slots read as blank. These are exact physical Tape operations. -/
theorem left_move_fields (c : Tape) (w : Symbol) (i : Nat) :
 (applyMove (c.write w) .left).head=atSlot c.left 0 ∧
 atSlot (applyMove (c.write w) .left).left i=atSlot c.left (i+1) ∧
 atSlot (applyMove (c.write w) .left).right i=
    (if i=0 then w else atSlot c.right (i-1)) := by
 rcases c with ⟨L,H,R⟩
 cases L <;> cases i <;> simp [atSlot,applyMove,Tape.write,Tape.moveLeft]

theorem right_move_fields (c : Tape) (w : Symbol) (i : Nat) :
 (applyMove (c.write w) .right).head=atSlot c.right 0 ∧
 atSlot (applyMove (c.write w) .right).left i=
    (if i=0 then w else atSlot c.left (i-1)) ∧
 atSlot (applyMove (c.write w) .right).right i=atSlot c.right (i+1) := by
 rcases c with ⟨L,H,R⟩
 cases R <;> cases i <;> simp [atSlot,applyMove,Tape.write,Tape.moveRight]

theorem stay_fields (c : Tape) (w : Symbol) (i : Nat) :
 (applyMove (c.write w) .stay).head=w ∧
 atSlot (applyMove (c.write w) .stay).left i=atSlot c.left i ∧
 atSlot (applyMove (c.write w) .stay).right i=atSlot c.right i := by
 exact ⟨rfl,rfl,rfl⟩

theorem padded_slot_blank (s : List Symbol) (i : Nat) (h : s.length ≤ i) :
 atSlot s i = Symbol.blank := by
 simp [atSlot,List.getElem?_eq_none (by omega)]

/-- The local padding guarantee for any physical run through paid time T.
A single zero/blank slot beyond the represented B region can be used by
the last slot's neighbor port, since B=input length+T+1. -/
theorem run_padding {k} (tm : TM k) (raw : BitString) (t T i : Nat)
 (ht : t ≤ T) (hi : raw.length + T + 1 ≤ i) :
 atSlot (steps tm (initConfig tm raw) t).tape.left i = Symbol.blank ∧
 atSlot (steps tm (initConfig tm raw) t).tape.right i = Symbol.blank := by
 have hs:=steps_tape_lengths tm (initConfig tm raw) t
 have hl:(initConfig tm raw).tape.left.length≤raw.length:=by cases raw <;>simp [initConfig,initTape]
 have hr:(initConfig tm raw).tape.right.length≤raw.length:=by cases raw <;>simp [initConfig,initTape]
 exact ⟨padded_slot_blank _ _ (by omega),padded_slot_blank _ _ (by omega)⟩

#print axioms left_move_fields
#print axioms right_move_fields
#print axioms stay_fields
#print axioms run_padding
end
end G2444
