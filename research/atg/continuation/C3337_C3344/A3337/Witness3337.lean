import Std
namespace A3337

/-- Exact literal historical 3-bit stroke and signed unit bits.  k is one-based. -/
def strokes : Nat → List Bool
| 0 => []
| k+1 => [true,false,false]++strokes k
def unitWord (k:Nat) (b:Bool) : List Bool :=
  [false,false,false,false,true,!b]++strokes k++[true,false,true,false,false,true]

theorem strokes_len (k:Nat) : (strokes k).length=3*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [strokes,ih,Nat.mul_succ,Nat.add_comm] <;> omega

theorem unit_len (k:Nat) (b:Bool) : (unitWord k b).length=3*(k+4) := by
  simp [unitWord,strokes_len,Nat.mul_add]

/-- Physically changing only the low bit of the negative sign token. -/
theorem flip_negative (k:Nat) : (unitWord k false).set 5 false=unitWord k true := by
  simp [unitWord]

def extendQuery (F:List Bool) (p:List Bool) : Nat → List Bool
| 0 => F
| k+1 => extendQuery F p k ++ unitWord (k+1) (p[k]?.getD false)

theorem query_length_bound (F p:List Bool) (k n:Nat) (h:k≤n) :
    (extendQuery F p k).length≤F.length+3*k*(n+4) := by
  induction k with
  | zero => simp [extendQuery]
  | succ k ih =>
    have hk:k≤n := by omega
    have hb:=ih hk
    have hm:3*(k+1+4)≤3*(n+4) := Nat.mul_le_mul_left 3 (by omega)
    calc
      (extendQuery F p (k+1)).length =
          (extendQuery F p k).length + 3*(k+1+4) := by simp [extendQuery,unit_len]
      _ ≤ F.length+3*k*(n+4)+3*(n+4) := Nat.add_le_add hb hm
      _ = F.length+3*(k+1)*(n+4) := by
        rw [show 3*(k+1)=3*k+3 by omega,Nat.add_mul]
        omega

/-- Greedy correct sign transport; false branch tested first. -/
theorem greedy_step {X : Type} (P:X→Prop) (bit:X→Bool) (answer:Bool)
    (hp:∃x,P x) (sign:answer=true ↔ ∃x,P x ∧ bit x=false) :
    ∃ x, P x ∧ bit x=(!answer) := by
  cases answer with
  | false =>
    obtain ⟨x,hx⟩:=hp
    refine ⟨x,hx,?_⟩
    cases h:bit x with
    | false => have := sign.mpr ⟨x,hx,h⟩; contradiction
    | true => rfl
  | true =>
    obtain ⟨x,hx,hb⟩:=sign.mp rfl
    exact ⟨x,hx,hb⟩

#print axioms strokes_len
#print axioms unit_len
#print axioms flip_negative
#print axioms query_length_bound
#print axioms greedy_step
end A3337
