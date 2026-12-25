import PaperIVUnaryPrime1090
import PaperIVPrimeConstruct1081
namespace ATG.PaperIVUnaryModArith1090
open ATG.PaperIVUnaryPrime1090 ATG.PaperIVSmallRemainder1088
open ATG.PaperIVPrimeConstruct1081

/-- Build x*y as actual unary concatenation; for base-field
residues all operand values are strictly below the polynomial numeric
prime cutoff, so even these unreduced small products are polynomial. -/
def times : List Unit → List Unit → List Unit
  | [],_ => []
  | _::xs,y => y++times xs y

theorem times_length (x y : List Unit) : (times x y).length=x.length*y.length := by
  induction x with
  | nil => simp [times]
  | cons a x ih => simp [times,ih,Nat.add_mul,Nat.add_comm]

def addMod (p x y : List Unit) : ResidueRun :=
  let a := x++y
  let z := unaryMod p a a
  ⟨z.value,z.ticks+4*(a.length+1)⟩

def mulMod (p x y : List Unit) : ResidueRun :=
  let a := times x y
  let z := unaryMod p a a
  ⟨z.value,z.ticks+4*(x.length+1)*(y.length+1)⟩

def addCost (B : Nat) := (2*B+1)*(4*(3*B+1)+1)+4*(2*B+1)
def mulCost (B : Nat) := (B*B+1)*(4*(B+B*B+1)+1)+4*(B+1)*(B+1)

theorem addMod_exact (p x y : List Unit) (hp : 0<p.length)
    (hx : x.length<p.length) (hy : y.length<p.length) :
    (addMod p x y).value.length=(x.length+y.length)%p.length ∧
      (addMod p x y).ticks≤addCost p.length := by
  obtain ⟨he,ht⟩ := unaryMod_exact p (x++y) (x++y) hp le_rfl
  simp only [List.length_append] at he ht
  refine ⟨he,?_⟩
  unfold addMod addCost
  simp only [List.length_append]
  have hm := Nat.mul_le_mul (show x.length+y.length+1≤2*p.length+1 by omega)
    (show 4*(p.length+(x.length+y.length)+1)+1≤4*(3*p.length+1)+1 by omega)
  omega

theorem mulMod_exact (p x y : List Unit) (hp : 0<p.length)
    (hx : x.length<p.length) (hy : y.length<p.length) :
    (mulMod p x y).value.length=(x.length*y.length)%p.length ∧
      (mulMod p x y).ticks≤mulCost p.length := by
  obtain ⟨he,ht⟩ := unaryMod_exact p (times x y) (times x y) hp le_rfl
  rw [times_length] at he ht
  refine ⟨he,?_⟩
  unfold mulMod mulCost
  have hp' := Nat.mul_le_mul hx.le hy.le
  have hprod := Nat.mul_le_mul (show x.length*y.length+1≤p.length*p.length+1 by omega)
    (show 4*(p.length+x.length*y.length+1)+1≤4*(p.length+p.length*p.length+1)+1 by omega)
  have hcopy := Nat.mul_le_mul (show x.length+1≤p.length+1 by omega) (show y.length+1≤p.length+1 by omega)
  nlinarith

/-- Exact correspondence of actual unary residue computation to the
base-field operations (arithmetic field proof remains C1081). -/
theorem addMod_zmod (p x y : List Unit) (hp : 0<p.length)
    (hx : x.length<p.length) (hy : y.length<p.length) :
    ((addMod p x y).value.length : ZMod p.length)=(x.length:ZMod p.length)+(y.length:ZMod p.length) := by
  letI : NeZero p.length := ⟨by omega⟩
  rw [(addMod_exact p x y hp hx hy).1,ZMod.natCast_mod,Nat.cast_add]

theorem mulMod_zmod (p x y : List Unit) (hp : 0<p.length)
    (hx : x.length<p.length) (hy : y.length<p.length) :
    ((mulMod p x y).value.length : ZMod p.length)=(x.length:ZMod p.length)*(y.length:ZMod p.length) := by
  letI : NeZero p.length := ⟨by omega⟩
  rw [(mulMod_exact p x y hp hx hy).1,ZMod.natCast_mod,Nat.cast_mul]

#print axioms times_length
#print axioms addMod_exact
#print axioms mulMod_exact
#print axioms addMod_zmod
#print axioms mulMod_zmod
end ATG.PaperIVUnaryModArith1090
