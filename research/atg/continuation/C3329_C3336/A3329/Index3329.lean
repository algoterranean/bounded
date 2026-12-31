import Std
namespace A3329

def payload : List Bool → Nat
| [] => 0
| b::bs => (if b then 2^bs.length else 0)+payload bs
def index (bs : List Bool) : Nat := 2^bs.length+payload bs

theorem payload_lt (bs : List Bool) : payload bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [payload,Nat.pow_succ] <;> omega

theorem index_range (bs : List Bool) :
    2^bs.length≤index bs ∧ index bs<2^(bs.length+1) := by
  have h:=payload_lt bs
  unfold index
  rw [Nat.pow_succ]
  omega

theorem stage_admission (bs : List Bool) (t S : Nat)
    (h: max (index bs) t≤S) : index bs≤S ∧ t≤S := by omega

def countWords : Nat → Nat
| 0 => 1
| n+1 => countWords n + 2^(n+1)

theorem count_words (n : Nat) : countWords n+1=2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countWords,Nat.pow_succ] at *
    omega

theorem restore_slots (s consumed left : Nat) (h : consumed+left=s) :
    consumed+left=s ∧ consumed≤s := by omega

theorem next_stage (s e : Nat) ( _h:1≤e) (he:e≤s) :
    e=s ∨ e+1≤s := by omega

#print axioms payload_lt
#print axioms index_range
#print axioms stage_admission
#print axioms count_words
#print axioms restore_slots
#print axioms next_stage
end A3329
