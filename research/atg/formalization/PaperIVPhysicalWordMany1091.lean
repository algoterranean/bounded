import PaperIVPhysicalWordStep1091
namespace ATG.PaperIVPhysical1091
open PNP.TM ATG.PaperIVPhysical1090

def debitTicks (t j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2*t+2*j+7+debitTicks (t+1) (j+1) n

theorem word_debit_many (L : List Symbol) (n j : Nat) (taken part rest : List Bool) :
    steps wordMachine (wordCursor L (n+part.length) j taken (part++rest))
      (debitTicks taken.length j part.length) =
      wordCursor L n (j+part.length) (taken++part) rest := by
  induction part generalizing taken j with
  | nil => simp [debitTicks]
  | cons b bs ih =>
    simp only [List.length_cons,List.cons_append,debitTicks]
    rw [steps_add wordMachine _ (2*taken.length+2*j+7)
      (debitTicks (taken.length+1) (j+1) bs.length)]
    rw [show n+(bs.length+1)=n+bs.length+1 by omega,
      word_debit L (n+bs.length) j taken (bs++rest) b]
    have hh := ih (j+1) (taken++[b])
    simp only [List.length_append,List.length_singleton] at hh
    rw [hh]
    simp [List.append_assoc]
    congr 1
    omega

theorem debitTicks_bound (t j n : Nat) :
    debitTicks t j n ≤ n*(2*(t+n)+2*(j+n)+7) := by
  induction n generalizing t j with
  | zero => simp [debitTicks]
  | succ n ih =>
    have h := ih (t+1) (j+1)
    have hEq : 2*(t+1+n)+2*(j+1+n)+7=2*(t+(n+1))+2*(j+(n+1))+7 := by omega
    rw [hEq] at h
    rw [debitTicks,Nat.add_mul,Nat.one_mul]
    have hh : 2*t+2*j+7≤2*(t+(n+1))+2*(j+(n+1))+7 := by omega
    omega

/-- Actual native extraction of a variable-length part specified by
an actual unary tally, with preserved bits and a physical moving
delimiter; at the reported clock all tally units are used. -/
theorem native_take_prefix (L : List Symbol) (part rest : List Bool) :
    steps wordMachine (wordCursor L part.length 0 [] (part++rest))
      (debitTicks 0 0 part.length) =
      wordCursor L 0 part.length part rest ∧
      debitTicks 0 0 part.length≤part.length*(4*part.length+7) := by
  constructor
  · simpa using word_debit_many L 0 0 [] part rest
  · have h := debitTicks_bound 0 0 part.length
    have he : 2*(0+part.length)+2*(0+part.length)+7=4*part.length+7 := by omega
    rwa [he] at h

#print axioms word_debit_many
#print axioms debitTicks_bound
#print axioms native_take_prefix
end ATG.PaperIVPhysical1091
