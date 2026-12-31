import Mathlib.Tactic.Ring
namespace ROOT3575
def rowWidth (q n T : Nat) := q+2+n+2+15*(T+1)
def rankSize (q b : Nat) := (q+2)*b
def traceSize (q b n T : Nat) := rankSize q b + (T+1)*rowWidth q n T+1
def cell2AtTerminal (q b n T : Nat) :=
  rankSize q b + T*rowWidth q n T + q+2+n+2+9*(T+1)
theorem cell2_before_end (q b n T : Nat) :
    cell2AtTerminal q b n T + 1 < traceSize q b n T := by
  unfold cell2AtTerminal traceSize rowWidth rankSize
  ring_nf
  omega
theorem cell2_after_rank (q b n T : Nat) : rankSize q b ≤ cell2AtTerminal q b n T := by
  unfold cell2AtTerminal
  omega
theorem final_cell_offset (q n T : Nat) :
    q+2+n+2+9*(T+1) =
      (q+2)+(n+2)+5*(T+1)+2*2*(T+1) := by ring
theorem final_cell_two_bits_fit (q n T : Nat) :
    q+2+n+2+9*(T+1)+2 ≤ rowWidth q n T := by
  unfold rowWidth
  omega
def highBit2 (truth : Bool) : Nat := if truth then 2 else 1
theorem highBit_reads (truth : Bool) :
    highBit2 truth / 2 = 1 ↔ truth = true := by cases truth <;> decide
theorem unary_degree_cap (n T d : Nat) (h : T ≤ 2^d) : T ≤ (n+2)^d :=
  h.trans (Nat.pow_le_pow_left (by omega) d)
theorem padded_runtime_bound (m k C : Nat) (hC : 0 < C) :
   (m+k+C) * 2^m ≤ 2^(m+m+k+C) := by
  have h : m+k+C ≤ 2^(m+k+C) := by
    induction m+k+C with
    | zero => decide
    | succ a ha =>
      rw [pow_succ]
      have hp : 1 ≤ 2^a := Nat.one_le_pow _ _ (by decide)
      omega
  calc
    (m+k+C)*2^m ≤ 2^(m+k+C)*2^m := Nat.mul_le_mul_right _ h
    _ = 2^(m+m+k+C) := by rw [← pow_add]; congr 1; omega
#print axioms cell2_before_end
#print axioms cell2_after_rank
#print axioms final_cell_offset
#print axioms final_cell_two_bits_fit
#print axioms highBit_reads
#print axioms unary_degree_cap
#print axioms padded_runtime_bound
end ROOT3575
