import Std
namespace ATG.Meta3106

-- A surrogate can be arbitrary OFF the target fiber. It agrees with
-- the actual projection at i when the actual earlier prefix matched.
theorem triangular_fiber {K : Type} (r : Nat)
    (actual surrogate target : Nat → K)
    (local_eq : ∀ i<r, (∀ j<i, actual j=target j) →
       surrogate i=actual i) :
    (∀ i<r, surrogate i=target i) ↔ (∀ i<r, actual i=target i) := by
  constructor
  · intro h
    have pref : ∀ k, k≤r → ∀ j<k, actual j=target j := by
      intro k
      induction k with
      | zero => intro hk j hj; omega
      | succ k ih =>
        intro hk j hj
        by_cases small : j<k
        · exact ih (by omega) j small
        · have he : j=k := by omega
          subst j
          have hp : ∀ j<k, actual j=target j := ih (by omega)
          rw [← local_eq k (by omega) hp]
          exact h k (by omega)
    exact pref r (by omega)
  · intro h i hi
    exact (local_eq i hi (fun j hj => h j (Nat.lt_trans hj hi))).trans (h i hi)

-- Full metadata reconstruction characterizes the same prefix if a
-- source uses only these fields, even when off-fiber receipts differ.
def elapsed (n core buffered route : Nat) : Nat :=
  n+core+buffered+4+route

theorem residual_exact (n core buffered route : Nat) :
    elapsed n core buffered route - n=core+buffered+4+route := by
  unfold elapsed
  omega

theorem alias_elapsed_shift (n n' core buffered route : Nat) :
    elapsed n core buffered route + n' =
    elapsed n' core buffered route + n := by
  unfold elapsed
  omega

def trShape (q b n t : Nat) : Nat :=
  (q+2)*b+(t+1)*(q+2+n+2+15*(t+1))+1

def clkShape (d t : Nat) : Nat := (d+1)*(t+1)+1

def capped (n t : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => min t ((n+2)*capped n t i)

theorem mul_min_cut (n t x : Nat) :
    min t ((n+2)*min t x)=min t ((n+2)*x) := by
  by_cases h : x≤t
  · rw [Nat.min_eq_right h]
  · have ht : t≤x := by omega
    rw [Nat.min_eq_left ht]
    have ha : t≤(n+2)*t := by
      have hh : 1≤n+2 := by omega
      simpa using Nat.mul_le_mul_right t hh
    have hb : t≤(n+2)*x := Nat.le_trans ha (Nat.mul_le_mul_left _ ht)
    rw [Nat.min_eq_left ha,Nat.min_eq_left hb]

theorem capped_exact (n t i : Nat) (ht : 1≤t) :
    capped n t i = min t ((n+2)^i) := by
  induction i with
  | zero => simp [capped,Nat.min_eq_right ht]
  | succ i ih =>
    rw [capped,ih,mul_min_cut,Nat.pow_succ,Nat.mul_comm ((n+2)^i)]

-- Marked clock bit uses exact row/column coordinates and capped value.
def clockCell (n t row col : Nat) : Bool := decide (col=capped n t row)

theorem clock_cell_exact (n t row col : Nat) (ht : 1≤t) :
    clockCell n t row col = decide (col=min t ((n+2)^row)) := by
  rw [clockCell,capped_exact n t row ht]

theorem metadata_shapes (q b n c p r d : Nat) :
   trShape q b n (elapsed n c p r) =
      (q+2)*b+(n+c+p+5+r)*(q+2+n+2+15*(n+c+p+5+r))+1 ∧
   clkShape d (elapsed n c p r)=(d+1)*(n+c+p+5+r)+1 := by
  have he : elapsed n c p r+1=n+c+p+5+r := by unfold elapsed; omega
  simp [trShape,clkShape,he]

#print axioms triangular_fiber
#print axioms residual_exact
#print axioms alias_elapsed_shift
#print axioms mul_min_cut
#print axioms capped_exact
#print axioms clock_cell_exact
#print axioms metadata_shapes
end ATG.Meta3106
