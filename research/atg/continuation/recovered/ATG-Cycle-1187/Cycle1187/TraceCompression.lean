import Std
set_option autoImplicit false
namespace Cycle1187

-- Actual decision trace codec row width from PaperI.Native.packTrace_length.
def decisionTraceSize (q n t w : Nat) : Nat :=
  (q+2)*w+(t+1)*(q+2+(n+2)+15*(t+1))+1

theorem trace_quadratic (q n t w : Nat) :
    15*(t+1)^2 ≤ decisionTraceSize q n t w := by
  unfold decisionTraceSize
  have hh : 15*(t+1) ≤ q+2+(n+2)+15*(t+1) := by omega
  have hm := Nat.mul_le_mul_left (t+1) hh
  calc
    15*(t+1)^2 = (t+1)*(15*(t+1)) := by rw [Nat.pow_two]; ac_rfl
    _ ≤ (t+1)*(q+2+(n+2)+15*(t+1)) := hm
    _ ≤ (q+2)*w+(t+1)*(q+2+(n+2)+15*(t+1))+1 := by omega

theorem no_materialized_own_record (q n t w cap : Nat)
    (hcap : cap ≤ 10*(t+1)) :
    cap < decisionTraceSize q n t w := by
  have hh := trace_quadratic q n t w
  have ht : (t+1) ≤ (t+1)^2 := by
    rw [Nat.pow_two]
    simpa using Nat.mul_le_mul_left (t+1) (show 1 ≤ t+1 by omega)
  have hm := Nat.mul_le_mul_left 15 ht
  omega

theorem old_clock_too_long (d t : Nat) (hd : 10 ≤ d) :
    10*(t+1) < (d+1)*(t+1)+1 := by
  have hm := Nat.mul_le_mul_right (t+1) (show 10 ≤ d+1 by omega)
  omega

def geom (b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 1+b*geom b k

theorem cumulative_growth (A b : Nat) (B : Nat → Nat)
    (step : ∀ j, B (j+1) ≤ A * B j ^ b) (k : Nat) :
    B k ≤ A ^ geom b k * B 0 ^ (b^k) := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    calc
      B (k+1) ≤ A*B k^b := step k
      _ ≤ A*(A^geom b k*B 0^(b^k))^b :=
        Nat.mul_le_mul_left A (Nat.pow_le_pow_left ih b)
      _ = A^geom b (k+1)*B 0^(b^(k+1)) := by
        rw [geom,Nat.mul_comm b (geom b k), Nat.pow_succ b, Nat.mul_pow,
          ← Nat.pow_mul, ← Nat.pow_mul]
        rw [Nat.pow_add,Nat.pow_one]
        ac_rfl

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
def val (a : Nat → Bool) (l : Lit) : Prop := a l.1 = l.2
def sat (a : Nat → Bool) (C : Clause) : Prop := ∃ l ∈ C, val a l
def taut (j : Nat) : Clause := [(j,false),(j,true)]
def padBlock (M : Nat) (C : Clause) : List Clause :=
  C::C::C.map (fun l => taut (M-l.1))
theorem taut_sat (a : Nat → Bool) (j : Nat) : sat a (taut j) := by
  cases h : a j
  · exact ⟨(j,false),by simp [taut],h⟩
  · exact ⟨(j,true),by simp [taut],h⟩
theorem padBlock_sat (a : Nat → Bool) (M : Nat) (C : Clause) :
    (∀ D ∈ padBlock M C, sat a D) ↔ sat a C := by
  constructor
  · intro h
    exact h C (by simp [padBlock])
  · intro h D hd
    unfold padBlock at hd
    rcases List.mem_cons.mp hd with he | hd
    · rw [he]
      exact h
    rcases List.mem_cons.mp hd with he | hd
    · rw [he]
      exact h
    obtain ⟨l,hl,he⟩ := List.mem_map.mp hd
    rw [← he]
    exact taut_sat a _

def tokens : Clause → Nat
  | [] => 2
  | l::xs => l.1+3+tokens xs

def blockTokens (cs : List Clause) : Nat := (cs.map tokens).sum

theorem triple_block_length (M i j k : Nat) (b c d : Bool)
    (hi : i≤M) (hj : j≤M) (hk : k≤M) :
    blockTokens (padBlock M [(i,b),(j,c),(k,d)]) = 6*M+46 := by
  simp [blockTokens,padBlock,taut,tokens]
  omega

#print axioms trace_quadratic
#print axioms no_materialized_own_record
#print axioms old_clock_too_long
#print axioms cumulative_growth
#print axioms taut_sat
#print axioms padBlock_sat
#print axioms triple_block_length
end Cycle1187
