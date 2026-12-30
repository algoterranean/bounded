import Std
namespace D2650

def nextCarry (B a d c : Nat) : Nat := (a*d+c)/B

theorem nextCarry_bound {B a d c : Nat} (hB : 0<B) (ha : 0<a)
    (hd : d<B) (hc : c<a) : nextCarry B a d c < a := by
  apply (Nat.div_lt_iff_lt_mul hB).2
  have h := Nat.mul_le_mul_left a (show d+1≤B by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem nextCarry_mono {B a d e c f : Nat} (hd : d≤e) (hc : c≤f) :
    nextCarry B a d c ≤ nextCarry B a e f :=
  Nat.div_le_div_right (Nat.add_le_add (Nat.mul_le_mul_left _ hd) hc)

def carry (B a : Nat) (digits : Nat→Nat) (c0 : Nat) : Nat→Nat
  | 0 => c0
  | n+1 => nextCarry B a (digits n) (carry B a digits c0 n)

theorem carry_bound {B a : Nat} {d : Nat→Nat} {c0 : Nat}
    (hB:0<B) (ha:0<a) (hd:∀ i,d i<B) (hc:c0<a) :
    ∀ n,carry B a d c0 n<a := by
  intro n; induction n with
  | zero => exact hc
  | succ n ih => exact nextCarry_bound hB ha (hd n) ih

-- Once a nondecreasing step is seen, every later step is nondecreasing.
theorem upward_persistent {B a : Nat} {d : Nat→Nat} {c0 : Nat}
    (hd:∀ n,d n≤d (n+1)) {i : Nat}
    (hi:carry B a d c0 i≤carry B a d c0 (i+1)) :
    ∀ k,carry B a d c0 (i+k)≤carry B a d c0 (i+k+1) := by
  intro k; induction k with
  | zero => simpa using hi
  | succ k ih =>
    rw [show i+(k+1)=i+k+1 by omega]
    change nextCarry B a (d (i+k)) (carry B a d c0 (i+k)) ≤
      nextCarry B a (d (i+k+1)) (carry B a d c0 (i+k+1))
    exact nextCarry_mono (hd _) ih

-- A strict downward step cannot follow an upward or even a flat step.
theorem downward_initial {B a : Nat} {d : Nat→Nat} {c0 : Nat}
    (hd:∀ n,d n≤d (n+1)) {i j : Nat} (hij:i≤j)
    (hj:carry B a d c0 (j+1)<carry B a d c0 j) :
    carry B a d c0 (i+1)<carry B a d c0 i := by
  by_cases h : carry B a d c0 (i+1)<carry B a d c0 i
  · exact h
  · have h' := upward_persistent (B:=B) (a:=a) (c0:=c0) hd (i:=i) (by omega) (j-i)
    rw [show i+(j-i)=j by omega] at h'
    omega

-- Count transitions via bounded variation, not a scan of exponentially many bits.
def changes (c : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => changes c n + if c n = c (n+1) then 0 else 1

theorem monotone_changes (c : Nat→Nat) (h:∀ n,c n≤c (n+1)) :
    ∀ n,changes c n+c 0≤c n := by
  intro n; induction n with
  | zero=>simp [changes]
  | succ n ih =>
    have hn:=h n
    unfold changes
    split <;> omega

theorem descending_changes (c : Nat→Nat) (n : Nat)
    (h:∀ i,i<n→c (i+1)≤c i) : changes c n+c n≤c 0 := by
  induction n with
  | zero=>simp [changes]
  | succ n ih=>
    have hn:=h n (by omega)
    have ih':=ih (fun i hi=>h i (by omega))
    unfold changes
    split <;> omega

theorem changes_split (c : Nat→Nat) (i k:Nat) :
    changes c (i+k)=changes c i+changes (fun j=>c (i+j)) k := by
  induction k with
  | zero=>simp [changes]
  | succ k ih=>
    rw [show i+(k+1)=i+k+1 by omega,changes,changes,ih]
    simp only [Nat.add_assoc]

theorem bounded_changes {B a : Nat} {d : Nat→Nat} {c0 : Nat}
    (hB:0<B) (ha:0<a) (hd:∀ i,d i<B) (hc:c0<a)
    (hm:∀ i,d i≤d (i+1)) (n:Nat) :
    changes (carry B a d c0) n ≤ 2*(a-1) := by
  let c:=carry B a d c0
  change changes c n ≤ _
  have bound : ∀ i,c i<a := carry_bound hB ha hd hc
  by_cases H:∃ i,i<n ∧ c i≤c (i+1)
  · obtain ⟨i,hin,hi⟩:=H
    -- Choose earliest step by elementary bounded induction.
    have least : ∀ m, (∃ t,t<m ∧ c t≤c (t+1)) →
        ∃ j,j<m ∧ c j≤c (j+1) ∧ ∀ t,t<j→c (t+1)≤c t := by
      intro m; induction m with
      | zero=>intro h; obtain ⟨t,ht,_⟩:=h; omega
      | succ m ih=>
        intro hh
        by_cases H0:∃ t,t<m ∧ c t≤c (t+1)
        · obtain ⟨j,hj,hs,hd0⟩:=ih H0
          exact ⟨j,by omega,hs,hd0⟩
        · obtain ⟨t,ht,hs⟩:=hh
          have ht0:t=m := by
            by_cases Ht:t<m
            · exact False.elim (H0 ⟨t,Ht,hs⟩)
            · omega
          subst t
          refine ⟨m,by omega,hs,?_⟩
          intro t ht
          by_cases Ht:c t≤c (t+1)
          · exact False.elim (H0 ⟨t,ht,Ht⟩)
          · omega
    obtain ⟨j,hjn,hj,first⟩:=least n ⟨i,hin,hi⟩
    have up:∀ k,c (j+k)≤c (j+k+1) := upward_persistent (B:=B) (a:=a) (c0:=c0) hm hj
    have downCount:=descending_changes c j first
    have upCount:=monotone_changes (fun k=>c (j+k)) up (n-j)
    have eq:=changes_split c j (n-j)
    simp only [Nat.add_zero] at upCount
    rw [show j+(n-j)=n by omega] at eq upCount
    have:=bound n
    have:=bound 0
    omega
  · have down:∀ i,i<n→c (i+1)≤c i := by
      intro i hi
      by_cases h:c (i+1)≤c i
      · exact h
      · exact False.elim (H ⟨i,hi,by omega⟩)
    have := descending_changes c n down
    have := bound 0
    omega

#print axioms nextCarry_bound
#print axioms nextCarry_mono
#print axioms carry_bound
#print axioms upward_persistent
#print axioms downward_initial
#print axioms bounded_changes
end D2650
