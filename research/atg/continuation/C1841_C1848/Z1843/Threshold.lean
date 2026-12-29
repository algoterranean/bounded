import Std
namespace Z1843

def weight : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + weight bs

def accepts (k : Nat) (bs : List Bool) : Prop := k ≤ weight bs

theorem threshold_step (k : Nat) (b : Bool) (bs : List Bool) :
    accepts (k+1) (b::bs) ↔
      (accepts (k+1) bs ∨ (b = true ∧ accepts k bs)) := by
  cases b <;> simp [accepts, weight] <;> omega

/-- Number of signed unknown leaves required for a threshold negative cut. -/
theorem threshold_cut (m k p u d : Nat) (hm : p+u=m)
    (_hk : 0<k) (hkm : k≤m) (_hp : p<k) (hd : d≤u) :
    p + (u-d) < k ↔ m-k+1 ≤ d := by omega

/-- A k-positive mask cannot avoid an (m-k+1)-leaf negative cut. -/
theorem intersects_cardinality (m k s d : Nat) (hk : k≤m)
    (hs : k≤s) (hd : m-k+1≤d) (hdisjoint : s+d≤m) : False := by omega

/-- On all-positive local predicates each live exposure promotes a new leaf. -/
theorem exact_progress (k p : Nat) (hp : p<k) :
    k-(p+1) < k-p := by omega

/-- A full gate-extension normalizer factors through the charged input word. -/
theorem gate_extension_factors {W B A : Type} (input : W → B)
    (rebuild : B → A) (u v : W) (h : input u=input v) :
    rebuild (input u)=rebuild (input v) := congrArg rebuild h

#print axioms threshold_step
#print axioms threshold_cut
#print axioms intersects_cardinality
#print axioms exact_progress
#print axioms gate_extension_factors
end Z1843
