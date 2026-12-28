import Std
namespace ROOT1423

-- The two-by-two parity phase matrix over GF(3) has inverse 2 times itself.
def phase3 (a b : Bool) : Fin 3 := if a && b then 2 else 1

theorem phase3_inverse (a b : Bool) :
    2 * (phase3 a false * phase3 false b + phase3 a true * phase3 true b) =
      (if a = b then 1 else 0) := by
  revert a b
  decide

-- GF(4) = GF(2)[z]/(z²+z+1), represented as (constant, z coefficient).
abbrev F4 := Bool × Bool

def fadd (a b : F4) : F4 := (xor a.1 b.1, xor a.2 b.2)
def fmul (a b : F4) : F4 :=
  (xor (a.1 && b.1) (a.2 && b.2), xor (xor (a.1 && b.2) (a.2 && b.1)) (a.2 && b.2))
def fone : F4 := (true,false)
def fzero : F4 := (false,false)
def fz : F4 := (false,true)
def phase4 (a b : Bool) : F4 := if a && b then fz else fone
-- inverse = (z+1)^(-1)*[[z,1],[1,1]] = z*[[z,1],[1,1]]
def inv4 (a b : Bool) : F4 := fmul fz (if !a && !b then fz else fone)

theorem phase4_inverse (a b : Bool) :
    fadd (fmul (phase4 a false) (inv4 false b)) (fmul (phase4 a true) (inv4 true b)) =
      (if a = b then fone else fzero) := by
  revert a b
  decide

theorem phase4_primitive : fmul fz (fmul fz fz) = fone ∧ fz ≠ fone := by decide

-- A fixed-residue restriction of the single Boolean selector gate; these
-- finite identities support the reconstruction, independently of rank theory.
def indic (j r : Fin 3) : F4 := if j = r then fone else fzero

theorem phase_selector4 (r : Fin 3) :
    fadd (fadd (indic 0 r) (fmul fz (indic 1 r))) (fmul (fmul fz fz) (indic 2 r)) =
      (if r = 0 then fone else if r = 1 then fz else fmul fz fz) := by
  revert r
  decide

-- Natural-rank interface only; geometric cut/rank statements are separate.
theorem selector_rank_bound (r0 r1 r2 R H : Nat)
    (h0 : r0 ≤ R) (h1 : r1 ≤ R) (h2 : r2 ≤ R) (hs : H ≤ r0+r1+r2) : H ≤ 3*R := by omega

theorem selector_rank_bound2 (r0 r1 R H : Nat)
    (h0 : r0 ≤ R) (h1 : r1 ≤ R) (hs : H ≤ r0+r1) : H ≤ 2*R := by omega

theorem centroid_component (n a b c : Nat) (h : a+b+c=n) :
    n ≤ 3*a ∨ n ≤ 3*b ∨ n ≤ 3*c := by omega

#print axioms phase3_inverse
#print axioms phase4_inverse
#print axioms phase4_primitive
#print axioms phase_selector4
#print axioms selector_rank_bound
#print axioms selector_rank_bound2
#print axioms centroid_component
end ROOT1423
