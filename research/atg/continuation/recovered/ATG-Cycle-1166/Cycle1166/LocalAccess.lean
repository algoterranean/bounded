import Std
set_option autoImplicit false
namespace Cycle1166

inductive ROM where
  | bit : Bool → ROM
  | branch : ROM → ROM → ROM

def compile (depth : Nat) (mem : List Bool → Bool) : ROM :=
  match depth with
  | 0 => .bit (mem [])
  | d+1 => .branch (compile d (fun s => mem (false::s)))
                     (compile d (fun s => mem (true::s)))

def lookup : ROM → List Bool → Option Bool
  | .bit b, [] => some b
  | .branch l r, false::s => lookup l s
  | .branch l r, true::s => lookup r s
  | _, _ => none

theorem lookup_compile (d : Nat) (mem : List Bool → Bool)
    (s : List Bool) (h : s.length = d) :
    lookup (compile d mem) s = some (mem s) := by
  induction d generalizing mem s with
  | zero =>
    cases s with
    | nil => rfl
    | cons b bs => simp at h
  | succ d ih =>
    cases s with
    | nil => simp at h
    | cons b bs =>
      have he : bs.length = d := by simpa using h
      cases b
      · exact ih (fun s => mem (false::s)) bs he
      · exact ih (fun s => mem (true::s)) bs he

def leaves : ROM → Nat
  | .bit _ => 1
  | .branch l r => leaves l + leaves r

theorem compile_leaves (d : Nat) (mem : List Bool → Bool) :
    leaves (compile d mem) = 2^d := by
  induction d generalizing mem with
  | zero => rfl
  | succ d ih =>
    simp [compile,leaves,ih,Nat.pow_succ,Nat.mul_two]

def nodes : ROM → Nat
  | .bit _ => 1
  | .branch l r => 1 + nodes l + nodes r

theorem compile_nodes (d : Nat) (mem : List Bool → Bool) :
    nodes (compile d mem) + 1 = 2^(d+1) := by
  induction d generalizing mem with
  | zero => rfl
  | succ d ih =>
    simp only [compile,nodes,Nat.pow_succ]
    have h1 := ih (fun s => mem (false::s))
    have h2 := ih (fun s => mem (true::s))
    rw [Nat.pow_succ] at h1 h2
    omega

def lookCost : ROM → List Bool → Nat
  | .branch l r, false::s => 1 + lookCost l s
  | .branch l r, true::s => 1 + lookCost r s
  | _, _ => 1

theorem compile_cost (d : Nat) (mem : List Bool → Bool)
    (s : List Bool) (h : s.length = d) :
    lookCost (compile d mem) s = d+1 := by
  induction d generalizing mem s with
  | zero =>
    cases s with
    | nil => rfl
    | cons b bs => simp at h
  | succ d ih =>
    cases s with
    | nil => simp at h
    | cons b bs =>
      have he : bs.length=d := by simpa using h
      cases b
      · rw [compile,lookCost,ih _ _ he]; omega
      · rw [compile,lookCost,ih _ _ he]; omega

theorem address_overhead (n L p : Nat) (h : L ≤ n+2) :
    (n+L+2)^p ≤ (2*(n+2))^p :=
  Nat.pow_le_pow_left (by omega) p

-- Length-honest unary recovery: enumerate candidate unary indices, then
-- replay their fixed generator and witness routine. Abstract finite cover.
def findValid (good : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | x::xs => if good x then some x else findValid good xs

theorem findValid_complete (good : Nat → Bool) (xs : List Nat) (x : Nat)
    (hx : x ∈ xs) (hg : good x = true) :
    ∃ y, findValid good xs = some y := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    by_cases ha : good a
    · exact ⟨a,by simp [findValid,ha]⟩
    · simp only [List.mem_cons] at hx
      rcases hx with he | hm
      · subst a; exact False.elim (ha hg)
      · obtain ⟨y,hy⟩ := ih hm
        exact ⟨y,by simpa [findValid,ha] using hy⟩

theorem honest_index_covered (good : Nat → Bool) (n m c : Nat)
    (hm : m ≤ (n+2)^c) (hg : good m = true) :
    ∃ j, findValid good (List.range ((n+2)^c+1)) = some j :=
  findValid_complete good _ m (List.mem_range.mpr (by omega)) hg

#print axioms lookup_compile
#print axioms compile_leaves
#print axioms compile_nodes
#print axioms compile_cost
#print axioms address_overhead
#print axioms findValid_complete
#print axioms honest_index_covered
end Cycle1166
