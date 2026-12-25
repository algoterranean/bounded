import PNP.TM.CleanTransducer

/-! Write a fixed binary prefix to the left of a fresh input. The prefix is
compiled into finite control; no uniform machine-description writer is assumed. -/
namespace PNP.TM.PrependBits
open PNP.Strings PNP.Complexity Tape

def bit (b : Bool) : TM 2 where
  start := 0
  transition := fun q s => match q.val with
    | 0 => ⟨.running 1, s, .left⟩
    | _ => ⟨.halted .accept, bitToSymbol b, .stay⟩

theorem bit_run (b : Bool) (word : BitString) :
    CleanOutputsWithin (bit b) word (b :: word) 2 := by
  refine ⟨2, Nat.le_refl _, _, rfl, ?_⟩
  cases word with
  | nil => exact ⟨rfl, ListEquiv.refl _, ListEquiv.blank_nil⟩
  | cons c rest => exact TapeEquiv.refl _

def states : BitString → Nat
  | [] => 1
  | _ :: rest => states rest + 2

def machine : (header : BitString) → TM (states header)
  | [] => identityTransducer
  | b :: rest => seq (machine rest) (bit b)

theorem states_eq (header : BitString) : states header = 2 * header.length + 1 := by
  induction header with
  | nil => rfl
  | cons b rest ih => simp only [states, List.length_cons, ih]; omega

theorem run (header word : BitString) :
    CleanOutputsWithin (machine header) word (header ++ word) (2 * header.length + 1) := by
  induction header with
  | nil => exact ⟨1, Nat.le_refl _, initTape word, rfl, TapeEquiv.refl _⟩
  | cons b rest ih =>
      obtain ⟨k, hk, t, ht, he⟩ := ih.seq (bit_run b (rest ++ word))
      exact ⟨k, by simp only [List.length_cons]; omega, t, ht, he⟩

theorem cleanPolyTime (header : BitString) : CleanPolyTimeFunction (header ++ ·) :=
  ⟨states header, machine header, [2 * header.length + 1], fun input => by
    simpa only [Polynomial.eval, Nat.mul_zero, Nat.add_zero] using run header input⟩

end PNP.TM.PrependBits
