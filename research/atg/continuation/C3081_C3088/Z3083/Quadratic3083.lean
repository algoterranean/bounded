import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace ATG.C3083
open scoped BigOperators
abbrev Bit := ZMod 2
abbrev V (r : Nat) := Fin r → Bit
def color {r : Nat} (x y : V r) : Bit := ∑ i, x i * y i

def polar {r : Nat} (u v a b : V r) : Bit := ∑ i, (u i*b i + a i*v i)

theorem polar_exact {r : Nat} (x y u v a b : V r) :
    color (fun i => x i+u i+a i) (fun i => y i+v i+b i)
      - color (fun i => x i+u i) (fun i => y i+v i)
      - color (fun i => x i+a i) (fun i => y i+b i)
      + color x y = polar u v a b := by
  unfold color polar
  rw [←Finset.sum_sub_distrib, ←Finset.sum_sub_distrib, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem constant_rectangle_isotropic {r : Nat} (x y u v a b : V r) (c : Bit)
    (h0 : color x y = c)
    (h1 : color (fun i => x i+u i) (fun i => y i+v i)=c)
    (h2 : color (fun i => x i+a i) (fun i => y i+b i)=c)
    (h3 : color (fun i => x i+u i+a i) (fun i => y i+v i+b i)=c) :
    polar u v a b=0 := by
  rw [←polar_exact x y u v a b,h0,h1,h2,h3]
  ring

theorem color_zero_count_remainder (r : Nat) :
    ∀ k : Nat, (2:Nat)^(2*r+1)+2^r ≠ 2^(r+1)*k := by
  have h : (2:Nat)^r>0 := Nat.pow_pos (by decide : 0<2)
  intro k hk
  have e : (2:Nat)^(2*r+1) = 2^r * (2*2^r) := by
    rw [show 2*r+1=r+(r+1) by omega, Nat.pow_add, Nat.pow_succ]
    ring
  rw [e, Nat.pow_succ] at hk
  have hk' : 2*2^r+1=2*k := by
    apply Nat.eq_of_mul_eq_mul_left h
    calc
      2^r*(2*2^r+1)=2^r*(2*2^r)+2^r := by ring
      _=2^r*2*k := hk
      _=2^r*(2*k) := by ring
  omega

#print axioms polar_exact
#print axioms constant_rectangle_isotropic
#print axioms color_zero_count_remainder
end ATG.C3083
