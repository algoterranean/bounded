import Std
namespace R2713

def weight : List Bool → Nat
  | [] => 0
  | b::xs => (if b then 1 else 0)+weight xs

def flip : List Bool → List Bool := List.map (! ·)

def lowMasks : Nat → Nat → List (List Bool)
  | 0,_ => [[]]
  | n+1,0 => (lowMasks n 0).map (false :: ·)
  | n+1,r+1 => (lowMasks n (r+1)).map (false :: ·) ++ (lowMasks n r).map (true :: ·)

theorem weight_flip (xs : List Bool) : weight (flip xs)+weight xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [flip,weight] at * <;> omega

theorem flip_length (xs : List Bool) : (flip xs).length=xs.length := by simp [flip]
theorem flip_twice (xs : List Bool) : flip (flip xs)=xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp_all [flip]

theorem lowMasks_mem (n r : Nat) (xs : List Bool) :
    xs ∈ lowMasks n r ↔ xs.length=n ∧ weight xs≤r := by
  induction n generalizing r xs with
  | zero => cases xs <;> simp [lowMasks,weight]
  | succ n ih =>
    cases xs with
    | nil => cases r <;> simp [lowMasks]
    | cons b xs =>
      cases b <;> cases r <;>
        simp [lowMasks,List.mem_map,weight,ih] <;> omega

def volume : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,0 => volume n 0
  | n+1,r+1 => volume n (r+1)+volume n r

theorem lowMasks_count (n r : Nat) : (lowMasks n r).length=volume n r := by
  induction n generalizing r with
  | zero => simp [lowMasks,volume]
  | succ n ih => cases r <;> simp [lowMasks,volume,ih]

def tailMasks (n r : Nat) : List (List Bool) :=
  lowMasks n r ++ (lowMasks n r).map flip

theorem tails_cover (n r : Nat) (xs : List Bool) (hlen : xs.length=n)
    (h : weight xs≤r ∨ n≤weight xs+r) : xs∈tailMasks n r := by
  rcases h with h|h
  · exact List.mem_append_left _ ((lowMasks_mem n r xs).mpr ⟨hlen,h⟩)
  · apply List.mem_append_right
    apply List.mem_map.mpr
    refine ⟨flip xs,(lowMasks_mem n r _).mpr ⟨by rwa [flip_length],?_⟩,flip_twice xs⟩
    have he := weight_flip xs
    omega

theorem tails_count (n r : Nat) : (tailMasks n r).length=2*volume n r := by
  simp [tailMasks,lowMasks_count,Nat.two_mul]

#print axioms weight_flip
#print axioms flip_length
#print axioms flip_twice
#print axioms lowMasks_mem
#print axioms lowMasks_count
#print axioms tails_cover
#print axioms tails_count
end R2713
