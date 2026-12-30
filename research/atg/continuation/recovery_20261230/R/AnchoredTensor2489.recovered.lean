import Std
namespace ATG.AnchoredTensor2489
abbrev Word := List Bool
def pairCode : Word → Word
  | [] => []
  | b::bs => b :: (!b) :: pairCode bs
def localEntry (w : Nat) (a b : Bool) : Nat :=
  if a=b then (if a then w else 1) else 0
def tensorEntry (w : Nat) : Word → Word → Nat
  | [], [] => 1
  | a::as, b::bs => localEntry w a b * tensorEntry w as bs
  | _, _ => 0
theorem pairCode_length (s : Word) : (pairCode s).length = 2*s.length := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [pairCode,ih]; omega
theorem pairCode_injective : Function.Injective pairCode := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all [pairCode]
  | cons a as ih =>
    intro b h
    cases b with
    | nil => simp [pairCode] at h
    | cons b bs =>
      simp only [pairCode,List.cons.injEq] at h
      have hh := ih h.2.2
      rw [h.1,hh]
theorem pairTensor (w : Nat) (a b : Word) :
    tensorEntry w (pairCode a) (pairCode b) =
      if a=b then w^a.length else 0 := by
  induction a generalizing b with
  | nil => cases b <;> simp [pairCode,tensorEntry]
  | cons a as ih =>
    cases b with
    | nil => simp [pairCode,tensorEntry]
    | cons b bs =>
      cases a <;> cases b <;>
        simp [pairCode,tensorEntry,localEntry,ih,Nat.pow_succ,Nat.mul_comm]
      all_goals split <;> simp_all
def boolWords : Nat → List Word
  | 0 => [[]]
  | k+1 => (boolWords k).map (false::·) ++ (boolWords k).map (true::·)
theorem boolWords_length (k : Nat) : (boolWords k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [boolWords,ih,Nat.pow_succ]; omega
theorem boolWords_nodup (k : Nat) : (boolWords k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [boolWords,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · exact List.Pairwise.map _ (fun a b h hab => h (List.cons.inj hab).2) ih
    · exact List.Pairwise.map _ (fun a b h hab => h (List.cons.inj hab).2) ih
    · intro a ha b hb h
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      simp at h
theorem boolWords_members_length (k : Nat) (s : Word) (h : s ∈ boolWords k) :
    s.length = k := by
  induction k generalizing s with
  | zero => simp [boolWords] at h; simp [h]
  | succ k ih =>
    simp only [boolWords,List.mem_append,List.mem_map] at h
    rcases h with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩ <;> simp [ih u hu]
def support (k : Nat) := (boolWords k).map pairCode
theorem support_cardinality (k : Nat) : (support k).length = 2^k := by
  simp [support,boolWords_length]
theorem support_nodup (k : Nat) : (support k).Nodup :=
  List.Pairwise.map _ (fun _ _ h h' => h (pairCode_injective h')) (boolWords_nodup k)
theorem support_diagonal (w k : Nat) (a b : Word) (ha : a ∈ support k) (hb : b ∈ support k) :
    tensorEntry w a b = if a=b then w^k else 0 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  rw [pairTensor,boolWords_members_length _ _ hu]
  by_cases h : u=v
  · subst v; simp
  · have hn : pairCode u ≠ pairCode v := fun he => h (pairCode_injective he)
    simp [h,hn]
theorem two_place_nonzero (w k m n : Nat) (hw : 0<w) (cop : m.Coprime n)
    (excess : w^k < m*n) : ¬ m ∣ w^k ∨ ¬ n ∣ w^k := by
  classical
  by_cases hm : m ∣ w^k
  · right
    intro hn
    exact (Nat.not_le_of_lt excess) (Nat.le_of_dvd (Nat.pow_pos hw)
      (cop.mul_dvd_of_dvd_of_dvd hm hn))
  · exact Or.inl hm
theorem balanced_two_place_blocker (w k m n r s : Nat) (hw : 0<w)
    (cop : m.Coprime n) (excess : w^k < m*n)
    (widthM : ¬ m ∣ w^k → 2^k ≤ r) (widthN : ¬ n ∣ w^k → 2^k ≤ s)
    (smallM : r < 2^k) (smallN : s < 2^k) : False := by
  rcases two_place_nonzero w k m n hw cop excess with hm|hn
  · exact (Nat.not_le_of_lt smallM) (widthM hm)
  · exact (Nat.not_le_of_lt smallN) (widthN hn)
#print axioms pairCode_length
#print axioms pairCode_injective
#print axioms pairTensor
#print axioms boolWords_length
#print axioms boolWords_nodup
#print axioms boolWords_members_length
#print axioms support_cardinality
#print axioms support_nodup
#print axioms support_diagonal
#print axioms two_place_nonzero
#print axioms balanced_two_place_blocker
end ATG.AnchoredTensor2489
