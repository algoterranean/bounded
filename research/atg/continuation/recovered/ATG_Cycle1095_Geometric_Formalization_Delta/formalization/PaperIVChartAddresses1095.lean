import Lean
namespace ATG.ChartAddresses1095
def span (g:Nat) := 1+3*g
def blockStart (g z x:Nat) := 1+g+(z*g+x)*span g
def valWire (g z x:Nat) :=
  match z with
  | 0 => 2+x
  | t+1 => blockStart g t x+span g
theorem prev_before_init (g z x u:Nat) (hu:u<g) :
    valWire g z u < blockStart g z x+1 := by
  cases z with
  | zero => simp [valWire,blockStart]; omega
  | succ t =>
    have hp : t*g+u+1 ≤ (t+1)*g+x := by rw [Nat.add_mul]; simp; omega
    have hq:=Nat.mul_le_mul_right (span g) hp
    rw [Nat.add_mul (t*g+u) 1 (span g),Nat.one_mul] at hq
    simp only [valWire,blockStart]
    omega
theorem initial_wire_before_block (g z x u:Nat) (hu:u<g) :
    2+u < blockStart g z x + 1 := by
  unfold blockStart
  omega
theorem blocks_disjoint (g z x z' x':Nat) (h:z*g+x<z'*g+x') :
    blockStart g z x+span g≤blockStart g z' x' := by
  have hp: z*g+x+1≤z'*g+x':=by omega
  have hq:=Nat.mul_le_mul_right (span g) hp
  rw [Nat.add_mul (z*g+x) 1 (span g),Nat.one_mul] at hq
  unfold blockStart
  omega
theorem block_inside (g d z x:Nat) (hz:z<d) (hx:x<g) :
    blockStart g z x+span g≤1+g+d*g*span g:=by
  have hp:z*g+x+1≤d*g:=by
    have hz':z+1≤d:=by omega
    have hh:=Nat.mul_le_mul_right g hz'
    simp only [Nat.add_mul,Nat.one_mul] at hh
    omega
  have hq:=Nat.mul_le_mul_right (span g) hp
  rw [Nat.add_mul (z*g+x) 1 (span g),Nat.one_mul] at hq
  unfold blockStart
  omega
#print axioms prev_before_init
#print axioms initial_wire_before_block
#print axioms blocks_disjoint
#print axioms block_inside
end ATG.ChartAddresses1095
