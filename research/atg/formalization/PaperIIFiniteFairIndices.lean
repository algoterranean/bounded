import PaperIIDynamicAmortized
/-! Concrete mathematical enumeration of ordered pairs by square shells.
The list is nested by literal prefix, not merely by set inclusion, and
its size is exactly n^2. This does not assume high-degree FP source
routines are executed while their descriptions are enumerated. -/
namespace ATG.PaperII.FiniteFairIndices

def shell (n : Nat) : List (Nat×Nat) :=
  ((List.range (n+1)).map (fun i=>(i,n)))++((List.range n).map (fun j=>(n,j)))

def squarePrefix : Nat→List (Nat×Nat)
  | 0 => []
  | n+1 => squarePrefix n++shell n

theorem shell_length (n : Nat) : (shell n).length=2*n+1 := by
  simp [shell]; omega

theorem shell_mem (n i j : Nat) :
    (i,j)∈shell n ↔ (i≤n ∧ j=n)∨(i=n ∧ j<n) := by
  simp [shell,List.mem_map,List.mem_range,Nat.lt_succ_iff,and_comm,eq_comm]
  constructor
  · rintro (⟨k,⟨h1,h2⟩,h3⟩|⟨k,⟨h1,h2⟩,h3⟩)
    · exact Or.inl ⟨h1,by omega⟩
    · exact Or.inr ⟨h1,by omega⟩
  · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
    · exact Or.inl ⟨i,⟨h1,rfl⟩,h2⟩
    · exact Or.inr ⟨j,⟨h1,rfl⟩,h2⟩


theorem square_length (n : Nat) : (squarePrefix n).length=n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [squarePrefix,List.length_append,ih,shell_length]
    simp [Nat.add_mul,Nat.mul_add]
    omega

theorem square_mem (n i j : Nat) : (i,j)∈squarePrefix n ↔ i<n ∧ j<n := by
  induction n with
  | zero => simp [squarePrefix]
  | succ n ih =>
    rw [squarePrefix,List.mem_append,ih,shell_mem]
    constructor
    · rintro (⟨hi,hj⟩|(⟨hi,hj⟩|⟨hi,hj⟩)) <;> omega
    · rintro ⟨hi,hj⟩
      by_cases hi':i=n
      · by_cases hj':j=n
        · exact Or.inr (Or.inl ⟨by omega,hj'⟩)
        · exact Or.inr (Or.inr ⟨hi',by omega⟩)
      · by_cases hj':j=n
        · exact Or.inr (Or.inl ⟨by omega,hj'⟩)
        · exact Or.inl ⟨by omega,by omega⟩

theorem square_prefix (n k : Nat) : ∃ tail,squarePrefix (n+k)=squarePrefix n++tail := by
  induction k with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    obtain ⟨tail,h⟩:=ih
    exact ⟨tail++shell (n+k),by rw [show n+(k+1)=n+k+1 by omega,squarePrefix,h,List.append_assoc]⟩

theorem nested_prefix (n m : Nat) (h:n≤m) : ∃ tail,squarePrefix m=squarePrefix n++tail := by
  obtain ⟨tail,ht⟩:=square_prefix n (m-n)
  rw [show n+(m-n)=m by omega] at ht
  exact ⟨tail,ht⟩

theorem fair_pair (i a b : Nat) :
    ∃ k,(i,a)∈squarePrefix k ∧ (i,b)∈squarePrefix k := by
  let k:=max i (max a b)+1
  refine ⟨k,(square_mem _ _ _).mpr ⟨?_,?_⟩,(square_mem _ _ _).mpr ⟨?_,?_⟩⟩
  all_goals
    dsimp [k]
    have h1:=Nat.le_max_left i (max a b)
    have h2:=Nat.le_max_right i (max a b)
    have h3:=Nat.le_max_left a b
    have h4:=Nat.le_max_right a b
    omega

theorem position_bound (n i j : Nat) (hi:i<n) (hj:j<n) :
    ∃ k<n*n,(squarePrefix n)[k]?=some (i,j) := by
  have hm: (i,j)∈squarePrefix n:=(square_mem _ _ _).mpr ⟨hi,hj⟩
  obtain ⟨k,hk,he⟩:=List.mem_iff_getElem.mp hm
  refine ⟨k,by simpa [square_length] using hk,?_⟩
  rw [List.getElem?_eq_getElem hk,he]

/-- Any supplied finite prefix of candidate pairs can be costed by a
fixed aggregate coefficient and maximal degree, independent of x.
This is only an arithmetic envelope, not an offline source evaluator. -/
def coeffSum (coeff : Nat×Nat→Nat) (ps : List (Nat×Nat)) :=
  (ps.map coeff).sum
def maxDegree (degree : Nat×Nat→Nat) (ps : List (Nat×Nat)) :=
  ps.foldl (fun n p=>max n (degree p)) 0

theorem degree_bound (d : Nat×Nat→Nat) (ps : List (Nat×Nat)) (p : Nat×Nat) (hp:p∈ps) :
    d p≤maxDegree d ps :=
  ATG.PaperII.Selector.foldMax_ge_mem d ps 0 hp

theorem poly_sum_bound (coeff degree : Nat×Nat→Nat) (ps : List (Nat×Nat)) (m D : Nat)
    (hD:∀ p∈ps,degree p≤D) (hm:1≤m) :
    (ps.map (fun p=>coeff p*m^degree p)).sum≤coeffSum coeff ps*m^D := by
  induction ps with
  | nil => simp [coeffSum]
  | cons p ps ih =>
    have hp:degree p≤D:=hD p (by simp)
    have htail:=ih (fun q hq=>hD q (by simp [hq]))
    have hpow: m^degree p≤m^D := Nat.pow_le_pow_right hm hp
    have hprod:=Nat.mul_le_mul_left (coeff p) hpow
    simp only [List.map_cons,List.sum_cons,coeffSum] at *
    rw [Nat.add_mul]
    exact Nat.add_le_add hprod htail

theorem envelope (coeff degree : Nat×Nat→Nat) (ps : List (Nat×Nat)) (m : Nat)
    (hm:1≤m) :
    (ps.map (fun p=>coeff p*m^degree p)).sum≤
      coeffSum coeff ps*m^maxDegree degree ps :=
  poly_sum_bound coeff degree ps m _ (fun p hp=>degree_bound degree ps p hp) hm

#print axioms shell_length
#print axioms shell_mem
#print axioms square_length
#print axioms square_mem
#print axioms square_prefix
#print axioms nested_prefix
#print axioms fair_pair
#print axioms position_bound
#print axioms degree_bound
#print axioms poly_sum_bound
#print axioms envelope
end ATG.PaperII.FiniteFairIndices
