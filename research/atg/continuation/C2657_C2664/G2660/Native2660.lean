import Coordinate2660
import CarryExist2642
import BinaryPVFormation
namespace ATG.G2660.Native
open ATG.G2660 ATG.BinaryPVFormation ATG.BinaryPVCut
noncomputable section

def Represents (x : Nat) (z : Nat→Bool) (e : Nat→Lit) : Prop :=
  ∀ i,x.testBit i=(e i).val z

def toggle (e : Nat→Lit) (k i : Nat) := if i<k+1 then (e i).flip else e i
def rshift (e : Nat→Lit) (s i : Nat) := e (i+s)
def lshift (e : Nat→Lit) (s i : Nat) := if i<s then .constant false else e (i-s)
def known (n i : Nat) := Lit.constant (n.testBit i)

theorem actual_identity (z : Nat) :
    Represents z z.testBit (fun i=> .coord i false) := by
  intro i; simp [Lit.val]

theorem succ_branches (x : Nat) (z : Nat→Bool) (e : Nat→Lit) (w : Nat)
    (h : Represents x z e)
    (hp:evalCode .succ (fun _=>x)<2^w) :
    ∃ k<w,Represents (evalCode .succ (fun _=>x)) z (toggle e k) := by
  obtain ⟨k,hk,hv⟩:=D2642.eligible_successor_interval x w hp
  refine ⟨k,hk,?_⟩
  intro i
  change (x+1).testBit i=_
  rw [hv i,h i]
  by_cases he:i<k+1 <;> simp [toggle,he,flip_val]

theorem msp_rep (x : Nat) (z : Nat→Bool) (e : Nat→Lit) (s : Nat)
    (h : Represents x z e) :
    Represents (evalCode .msp ![x,s]) z (rshift e s) := by
  intro i
  change (x/2^s).testBit i=_
  rw [D2642.right_shift_address,h]
  rfl

theorem pow_mul_rep (x : Nat) (z : Nat→Bool) (e : Nat→Lit) (s : Nat)
    (h : Represents x z e) :
    Represents (evalCode .mul ![2^s,x]) z (lshift e s) := by
  intro i
  change (2^s*x).testBit i=_
  rw [D2642.left_shift_address]
  by_cases hi:i<s
  · simp [lshift,hi,Lit.val]
  · simpa [lshift,hi] using h (i-s)

theorem len_branches (x w : Nat) (z : Nat→Bool) (h:x<2^w) :
    ∃ ℓ≤w,Represents (evalCode .len (fun _=>x)) z (known ℓ) :=
  ⟨x.size,Nat.size_le.mpr h,fun _=>rfl⟩

theorem smash_known (x y : Nat) (z : Nat→Bool) (a b : Nat)
    (ha:x.size=a) (hb:y.size=b) :
    Represents (evalCode .smash ![x,y]) z (known (2^(a*b))) := by
  subst a; subst b; intro i; rfl

/-- For a short known addend, choose actual low bits and a single
upper carry boundary. The high suffix is coordinate-preserving
except for the finite toggle interval. -/
theorem short_high_branches (x b S w : Nat)
    (z : Nat→Bool) (e : Nat→Lit)
    (hr : Represents x z e) (hb:b<2^S)
    (hp:evalCode .add ![x,b]<2^w) :
    ∃ lo<2^S,∃ c≤1,∃ k≤w,
      lo=x%2^S ∧ c=(lo+b)/2^S ∧
      (∀ i<S,(evalCode .add ![x,b]).testBit i=((lo+b)%2^S).testBit i) ∧
      (∀ j, (evalCode .add ![x,b]).testBit (j+S) =
        if c=1 ∧ j<k+1 then !((e (j+S)).val z) else (e (j+S)).val z) := by
  have hpow:=Nat.two_pow_pos S
  let lo:=x%2^S
  let hi:=x/2^S
  let carry:=(lo+b)/2^S
  have hlo:lo<2^S:=Nat.mod_lt _ hpow
  have hx:x=2^S*hi+lo:=by dsimp [hi,lo]; have := Nat.mod_add_div x (2^S);omega
  have h := D2642.addition_split hi lo b S hlo hb
  change (2^S*hi+lo+b)%2^S=(lo+b)%2^S ∧
      (2^S*hi+lo+b)/2^S=hi+carry ∧ carry≤1 at h
  rw [←hx] at h
  have hc:=h.2.2
  have hr' : ∀ j,hi.testBit j=(e (j+S)).val z := by
    intro j
    change (x/2^S).testBit j=_
    rw [D2642.right_shift_address,hr]
  have hbound:hi+carry<2^w := by
    rw [←h.2.1]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp
  have loweq : ∀ i<S,(evalCode .add ![x,b]).testBit i=((lo+b)%2^S).testBit i := by
    intro i hi
    change (x+b).testBit i=_
    rw [←h.1,Nat.testBit_mod_two_pow]
    simp [hi]
  by_cases hzero:carry=0
  · refine ⟨lo,hlo,carry,hc,0,by omega,rfl,rfl,loweq,?_⟩
    intro j
    change (x+b).testBit (j+S)=_
    rw [Nat.testBit_add,h.2.1,hzero,Nat.add_zero,hr']
    simp
  · have hone:carry=1:=Nat.le_antisymm hc (Nat.pos_of_ne_zero hzero)
    obtain ⟨k,hk,he⟩:=D2642.eligible_successor_interval hi w (by simpa [hone] using hbound)
    refine ⟨lo,hlo,carry,hc,k,by omega,rfl,rfl,loweq,?_⟩
    intro j
    change (x+b).testBit (j+S)=_
    rw [Nat.testBit_add,h.2.1,hone,he j,hr']
    simp

#print axioms actual_identity
#print axioms succ_branches
#print axioms msp_rep
#print axioms pow_mul_rep
#print axioms len_branches
#print axioms smash_known
#print axioms short_high_branches
end
end ATG.G2660.Native
