import Std
/- Recreated after scratch loss from retained context; not original bytes. -/
namespace ATG.PAResearch.Recovery
abbrev TypeWord := List Bool

def allTypes : Nat→List TypeWord
  | 0=>[[]]
  | n+1 => (allTypes n).map (false::·) ++ (allTypes n).map (true::·)

def ones : TypeWord→Nat
  | []=>0
  | b::w=>b.toNat+ones w

def zeros : TypeWord→Nat
  | []=>0
  | b::w=>(!b).toNat+zeros w

theorem zeros_ones (w : TypeWord) : zeros w + ones w=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [zeros,ones] <;> omega

theorem allTypes_length (n : Nat) : (allTypes n).length=2^n := by
  induction n with
  | zero => decide
  | succ n ih => simp [allTypes,ih,Nat.pow_succ]; omega

theorem allTypes_word_length (n : Nat) (w : TypeWord) (h:w∈allTypes n) :
    w.length=n := by
  induction n generalizing w with
  | zero => simpa [allTypes] using h
  | succ n ih =>
    simp only [allTypes,List.mem_append,List.mem_map] at h
    rcases h with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩
    all_goals simp [ih _ hr]

def weight (w : TypeWord) : Nat := 4^(zeros w)

def weightSum : List TypeWord→Nat
  | []=>0
  | w::ws=>weight w + weightSum ws

theorem weightSum_append (l r : List TypeWord) :
    weightSum (l++r)=weightSum l+weightSum r := by
  induction l <;> simp_all [weightSum,Nat.add_assoc]

theorem weightSum_true (l : List TypeWord) :
    weightSum (l.map (true::·))=weightSum l := by
  induction l <;> simp_all [weightSum,weight,zeros]

theorem weightSum_false (l : List TypeWord) :
    weightSum (l.map (false::·))=4*weightSum l := by
  induction l with
  | nil=>rfl
  | cons w l ih=>
    simp only [List.map_cons,weightSum,weight,zeros,Bool.not_false,Bool.toNat_true]
    rw [ih]
    rw [Nat.add_comm 1 (zeros w),Nat.pow_succ]
    omega

theorem weightSum_all (n : Nat) : weightSum (allTypes n)=5^n := by
  induction n with
  | zero=>decide
  | succ n ih=>
    rw [allTypes,weightSum_append,weightSum_true,weightSum_false,ih,Nat.pow_succ]
    omega

theorem weightSum_filter_le (l : List TypeWord) (p : TypeWord→Bool) :
    weightSum (l.filter p)≤weightSum l := by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons w l ih=>
    by_cases h : p w=true
    · simp [h,weightSum,ih]
    · have h' : p w=false := by
        cases e:p w <;> simp_all
      simp [h',weightSum]
      omega

theorem weightSum_lower (l : List TypeWord) (c : Nat)
    (h : ∀ w∈l,c≤weight w) : l.length*c≤weightSum l := by
  induction l with
  | nil=>simp [weightSum]
  | cons w l ih=>
    have hw:=h w (by simp)
    have hl:=ih (fun x hx=>h x (by simp [hx]))
    simp only [List.length_cons,weightSum,Nat.add_mul]
    omega

def retained (k : Nat) : List TypeWord :=
  (allTypes (5*k)).filter (fun w=>ones w<k)

theorem retained_weight (k : Nat) (w : TypeWord) (h:w∈retained k) :
    4^(4*k)≤weight w := by
  simp only [retained,List.mem_filter,decide_eq_true_eq] at h
  have hl:=allTypes_word_length _ _ h.1
  have hc:=zeros_ones w
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem retained_bound (k : Nat) :
    (retained k).length * 4^(4*k) ≤ 5^(5*k) := by
  exact Nat.le_trans (weightSum_lower _ _ (retained_weight k))
    (by rw [←weightSum_all (5*k)]; exact weightSum_filter_le _ _)

theorem retained_strict (k : Nat) (hk:0<k) :
    (retained k).length < 2^(5*k) := by
  have hbound:=retained_bound k
  have hp : 0<4^(4*k) := Nat.pow_pos (by decide)
  have hstrict : 5^(5*k)<2^(5*k)*4^(4*k) := by
    rw [Nat.pow_mul 5 5 k,Nat.pow_mul 2 5 k,Nat.pow_mul 4 4 k,←Nat.mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  by_cases h : (retained k).length < 2^(5*k)
  · exact h
  have hge : 2^(5*k)≤(retained k).length := by omega
  have hm:=Nat.mul_le_mul_right (4^(4*k)) hge
  omega

def diagonalCoeff (a b : Nat) : TypeWord→Nat
  | []=>1
  | bit::w=>(if bit then a else b)*diagonalCoeff a b w

theorem diagonalCoeff_exact (a b : Nat) (w : TypeWord) :
    diagonalCoeff a b w=a^(ones w)*b^(zeros w) := by
  induction w with
  | nil=>simp [diagonalCoeff,ones,zeros]
  | cons bit w ih =>
    cases bit <;> simp [diagonalCoeff,ones,zeros,ih,Nat.pow_add] <;> ac_rfl

def failedCoeff := diagonalCoeff (2^14) (3^14)
def anchorCoeff := diagonalCoeff 4 9

theorem discarded_div_two (k : Nat) (w : TypeWord) (h:k≤ones w) :
    2^(14*k) ∣ failedCoeff w := by
  rw [failedCoeff,diagonalCoeff_exact,←Nat.pow_mul,←Nat.pow_mul]
  have he:14*k≤14*ones w:=Nat.mul_le_mul_left _ h
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le he
  refine ⟨2^d*3^(14*zeros w),?_⟩
  rw [hd,Nat.pow_add,Nat.mul_assoc]

theorem discarded_div_three (k : Nat) (w : TypeWord) (h:k≤zeros w) :
    3^(14*k) ∣ failedCoeff w := by
  rw [failedCoeff,diagonalCoeff_exact,←Nat.pow_mul,←Nat.pow_mul]
  have he:14*k≤14*zeros w:=Nat.mul_le_mul_left _ h
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le he
  refine ⟨2^(14*ones w)*3^d,?_⟩
  rw [hd,Nat.pow_add]
  ac_rfl

theorem precision_strict (k : Nat) (hk:0<k) :
    2^(14*k)*3^(14*k)>26^(5*k) := by
  rw [←Nat.mul_pow,Nat.pow_mul 6 14 k,Nat.pow_mul 26 5 k]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

#print axioms allTypes_length
#print axioms weightSum_all
#print axioms retained_bound
#print axioms retained_strict
#print axioms diagonalCoeff_exact
#print axioms discarded_div_two
#print axioms discarded_div_three
#print axioms precision_strict
end ATG.PAResearch.Recovery
