import Std

namespace ATG.R3509

-- Actual tagged witness relation used by the factoring reduction.
inductive Tag where
 | factor | rootA | rootB | rootAB
deriving DecidableEq, Repr

def factorOK (n u:Nat):Bool :=
 1<u && u<n && n%u=0
def rootOK (n x u:Nat):Bool :=
 u<n && (u*u)%n=x%n
def witnessOK (n a b u:Nat):Tag→Bool
 | .factor=>factorOK n u
 | .rootA=>rootOK n a u
 | .rootB=>rootOK n b u
 | .rootAB=>rootOK n (a*b) u

theorem factor_sound {n u:Nat}(h:factorOK n u=true):
 1<u∧u<n∧n%u=0:=by
 simpa [factorOK,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] using h

theorem nonsquare_only_factor {n a b u:Nat}{tag:Tag}
 (ha:∀z,rootOK n a z=false)
 (hb:∀z,rootOK n b z=false)
 (hab:∀z,rootOK n (a*b) z=false)
 (hw:witnessOK n a b u tag=true):
 tag=.factor∧1<u∧u<n∧n%u=0:=by
 cases tag
 · exact ⟨rfl,factor_sound hw⟩
 · simp [witnessOK,ha u] at hw
 · simp [witnessOK,hb u] at hw
 · simp [witnessOK,hab u] at hw

-- If the quotient by squares has ≥4 elements, pairs of two
-- distinct nonzero cosets form at least a quarter of all pairs.
theorem quarter_coset_pairs (r:Nat)(hr:4≤r):
 r*r ≤ 4*((r-1)*(r-2)):=by
 have h1:r≤2*(r-1):=by omega
 have h2:r≤2*(r-2):=by omega
 calc r*r≤(2*(r-1))*(2*(r-2)):=Nat.mul_le_mul h1 h2
      _=4*((r-1)*(r-2)):=by
        change _=(2*2)*((r-1)*(r-2));ac_rfl

-- Sampling a,b from the whole nonzero residue interval avoids
-- rejection sampling: any nonunit immediately gives a factor.
-- If unit-unit pairs contain at least 1/4 bad-square pairs,
-- the union of immediate-factor and bad-square pairs is ≥1/4.
theorem quarter_mixed_pairs (total units bad:Nat)
 (hu:units≤total)(hb:units≤4*bad):
 total≤4*(total-units+bad):=by omega

-- Generic finite witness extraction after adding true universal
-- axioms: the alternative witness would violate a true axiom.
-- This is just logical elimination, not the Buss/Wilkie theorem.
theorem remove_true_axiom_alternative {X Z Y:Type}
 (A:Z→Prop)(R:X→Y→Prop)(hA:∀z,A z)
 (g:X→Z×Y)(hg:∀x,¬A (g x).1∨R x (g x).2):
 ∀x,R x (g x).2:=by
 intro x
 exact (hg x).elim (fun hn=>False.elim (hn (hA _))) id

#print axioms factor_sound
#print axioms nonsquare_only_factor
#print axioms quarter_coset_pairs
#print axioms quarter_mixed_pairs
#print axioms remove_true_axiom_alternative
end ATG.R3509
