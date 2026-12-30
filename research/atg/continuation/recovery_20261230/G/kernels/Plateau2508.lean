import Std
namespace ATG.PA2508
def bitRank (n : Nat) (b : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | n+1 => bitRank n b + if b n then 1 else 0
theorem rank_cap (n : Nat) (b : Nat→Bool) : bitRank n b ≤ n := by
  induction n with
  | zero => simp [bitRank]
  | succ n ih =>
    simp [bitRank]
    split <;> omega
theorem rank_mono (n : Nat) (p q : Nat→Bool)
    (h : ∀ j<n, p j=true → q j=true) :
    bitRank n p ≤ bitRank n q := by
  induction n with
  | zero => simp [bitRank]
  | succ n ih =>
    have hi := ih (fun j hj => h j (by omega))
    have hn := h n (by omega)
    cases hp : p n <;> cases hq : q n <;>
      simp [hp,hq] at hn <;> simp [bitRank,hp,hq] <;> omega
theorem equal_rank_of_monotone (n : Nat) (p q : Nat→Bool)
    (h : ∀ j<n, p j=true → q j=true)
    (heq : bitRank n p=bitRank n q) :
    ∀ j<n, p j=q j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have hi := rank_mono n p q (fun j hj => h j (by omega))
    have hn := h n (by omega)
    have hb : p n=q n := by
      cases hp:p n <;> cases hq:q n <;>
        simp [hp,hq] at hn <;> simp [bitRank,hp,hq] at heq <;>
        first | rfl | omega
    have hpq : bitRank n p=bitRank n q := by
      simp only [bitRank,hb] at heq
      omega
    intro j hj
    by_cases hje : j=n
    · simpa [hje] using hb
    · exact ih (fun i hi => h i (by omega)) hpq j (by omega)
theorem strict_accum (r : Nat→Nat) (m : Nat)
    (h : ∀ i<m, r i < r (i+1)) : r 0+m ≤ r m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi := ih (fun i hi => h i (by omega))
    have hm := h m (by omega)
    omega
theorem rank_plateau (r : Nat→Nat) (S : Nat)
    (hcap : ∀ i≤S+1, r i≤S)
    (hmono : ∀ i≤S, r i≤r (i+1)) :
    ∃ i≤S, r i=r (i+1) := by
  classical
  by_cases h : ∃ i≤S, r i=r (i+1)
  · exact h
  · have hstrict : ∀ i<S+1, r i<r (i+1) := by
      intro i hi
      exact Nat.lt_of_le_of_ne (hmono i (by omega)) (fun he => h ⟨i,by omega,he⟩)
    have hi := strict_accum r (S+1) hstrict
    have hk := hcap (S+1) (by omega)
    omega
theorem adjacent_truth_plateau (S : Nat) (c : Nat→Nat→Bool)
    (h : ∀ i≤S, ∀ j<S, c i j=true → c (i+1) j=true) :
    ∃ i≤S, ∀ j<S, c i j=c (i+1) j := by
  obtain ⟨i,hi,he⟩ := rank_plateau (fun i => bitRank S (c i)) S
    (fun i _ => rank_cap S (c i))
    (fun i hi => rank_mono S (c i) (c (i+1)) (h i hi))
  exact ⟨i,hi,equal_rank_of_monotone S (c i) (c (i+1)) (h i hi) he⟩
theorem mono_between (r : Nat→Nat) (h : ∀ i, r i≤r (i+1))
    (i j : Nat) (hij : i≤j) : r i≤r j := by
  induction j with
  | zero =>
    have hi : i=0 := by omega
    simp [hi]
  | succ j ih =>
    by_cases he : i=j+1
    · simp [he]
    · exact Nat.le_trans (ih (by omega)) (h j)
theorem block_rank_plateau (r : Nat→Nat) (S K : Nat)
    (cap : ∀ i, r i≤S) (mono : ∀ i, r i≤r (i+1)) :
    ∃ i≤S, ∀ j, i*K≤j → j≤(i+1)*K → r j=r (i*K) := by
  obtain ⟨i,hi,he⟩ := rank_plateau (fun i => r (i*K)) S
    (fun i _ => cap (i*K))
    (fun i _ => mono_between r mono _ _ (Nat.mul_le_mul_right K (by omega)))
  refine ⟨i,hi,?_⟩
  intro j hj1 hj2
  have h1 := mono_between r mono _ _ hj1
  have h2 := mono_between r mono _ _ hj2
  omega
#print axioms block_rank_plateau
#print axioms rank_cap
#print axioms rank_mono
#print axioms equal_rank_of_monotone
#print axioms strict_accum
#print axioms rank_plateau
#print axioms adjacent_truth_plateau
end ATG.PA2508
