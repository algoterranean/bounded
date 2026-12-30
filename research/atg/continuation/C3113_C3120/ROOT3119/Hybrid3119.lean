import Std
namespace ATG.Hybrid3119

def val : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 2^bs.length else 0)+val bs

def pad (r:Nat)(c:List Bool):List Bool := c++List.replicate (r-c.length) false

def rank (r:Nat)(c:List Bool):Nat := val (pad r c)

theorem val_bound (xs:List Bool):val xs<2^xs.length := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    rw [val,List.length_cons,Nat.pow_succ]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem pad_length (r:Nat)(c:List Bool)(hc:c.length≤r):
    (pad r c).length=r := by simp [pad]; omega

theorem rank_bound (r:Nat)(c:List Bool)(hc:c.length≤r):rank r c<2^r := by
  unfold rank
  have h:=val_bound (pad r c)
  rwa [pad_length r c hc] at h

theorem val_prefix_lt (pre xs ys:List Bool)
    (h:xs.length=ys.length)(hlt:val xs<val ys):
    val (pre++xs)<val (pre++ys) := by
  induction pre with
  | nil => simpa using hlt
  | cons b bs ih =>
    simp only [List.cons_append,val,List.length_append,h]
    omega

theorem zeros_val (n:Nat):val (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,val,ih]

theorem one_later_pos (a b:List Bool):0<val (a++true::b) := by
  induction a with
  | nil => simp [val]; exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_right _ _)
  | cons x xs ih => simp only [List.cons_append,val]; omega

/-- A repair earlier than the end of the previous checkpoint is still
    strictly improving, even if we discard all its later bits. -/
theorem repair_inside (r:Nat)(p tail:List Bool)
    (h:(p++false::tail).length≤r):
    rank r (p++false::tail)<rank r (p++[true]) := by
  have hp:(p++[true]).length≤r := by simp at h ⊢; omega
  unfold rank pad
  simp only [List.append_assoc,List.cons_append]
  apply val_prefix_lt p
  · simp; simp at h hp; omega
  · simp only [val,Bool.false_eq_true,if_false,if_true,Nat.zero_add,List.nil_append]
    have hh:=val_bound (tail++List.replicate (r-(p++false::tail).length) false)
    have he:(tail++List.replicate (r-(p++false::tail).length) false).length =
        (List.replicate (r-(p++[true]).length) false).length := by
      simp at h hp ⊢; omega
    rw [he] at hh
    exact Nat.lt_of_lt_of_le hh (Nat.le_add_right _ (val (List.replicate (r-(p++[true]).length) false)))

/-- A repair later than the previous checkpoint adds a positive bit after
    its former zero padding. It need not preserve any old suffix. -/
theorem repair_beyond (r:Nat)(c tail:List Bool)
    (h:(c++tail++[true]).length≤r):
    rank r c<rank r (c++tail++[true]) := by
  unfold rank pad
  rw [List.append_assoc c tail [true],List.append_assoc c (tail++[true])]
  apply val_prefix_lt c
  · simp; simp at h; omega
  · rw [zeros_val,List.append_assoc]
    exact one_later_pos tail _

/-- The old checkpoint and the new first-repaired key have comparable
    prefixes: either the repair lies inside it on a 0, or follows it.
    This is the invariant enabling a mixed replay scheduler. -/
theorem repair_progress (r:Nat)(old p:List Bool)
    (ho:old.length≤r)(hn:(p++[true]).length≤r)
    (h:(∃ tail, old=p++false::tail)∨(∃ tail,p=old++tail)):
    rank r old<rank r (p++[true]) := by
  rcases h with ⟨tail,rfl⟩|⟨tail,rfl⟩
  · exact repair_inside r p tail ho
  · exact repair_beyond r old tail hn

/-- Actual number of repairs is bounded by the checkpoint integer, not
    by a claim that complete replays' suffixes are preserved. -/
theorem repair_count (r n:Nat)(c:Nat→List Bool)
    (hstep:∀ i<n,rank r (c i)<rank r (c (i+1))):
    n≤rank r (c n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hprev:=ih (fun i hi=>hstep i (by omega))
    have hnext:=hstep n (by omega)
    omega

theorem finite_repair_bound (r n:Nat)(c:Nat→List Bool)
    (hlen:(c n).length≤r)
    (hstep:∀ i<n,rank r (c i)<rank r (c (i+1))):
    n<2^r := Nat.lt_of_le_of_lt (repair_count r n c hstep) (rank_bound r (c n) hlen)

#print axioms pad_length
#print axioms rank_bound
#print axioms repair_inside
#print axioms repair_beyond
#print axioms repair_progress
#print axioms repair_count
#print axioms finite_repair_bound
end ATG.Hybrid3119
