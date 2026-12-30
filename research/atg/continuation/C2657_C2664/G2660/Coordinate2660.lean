import Std
namespace ATG.G2660

/-- Actual literal output bit: a known constant or a possibly complemented
input coordinate, e.g. after a fixed shift or a known carry interval. -/
inductive Lit where
  | constant (b : Bool)
  | coord (i : Nat) (neg : Bool)
  deriving DecidableEq, Repr
def Lit.val (z : Nat→Bool) : Lit→Bool
  | .constant b => b
  | .coord i s => z i != s
def Lit.flip : Lit→Lit
  | .constant b => .constant (!b)
  | .coord i s => .coord i (!s)

theorem flip_val (z : Nat→Bool) (l : Lit) : l.flip.val z= !(l.val z) := by
  cases l with
  | constant b => rfl
  | coord i b => cases b <;> cases hz:z i <;> simp [Lit.flip,Lit.val,hz]

def fill (p : Nat→Option Bool) (z : Nat→Bool) (i : Nat) : Bool :=
  (p i).getD (z i)

def compatible (p : Nat→Option Bool) (z : Nat→Bool) : Prop :=
  ∀ i b,p i=some b→z i=b

theorem fill_compatible (p : Nat→Option Bool) (z : Nat→Bool)
    (h : compatible p z) : fill p z=z := by
  funext i
  cases hp:p i with
  | none => simp [fill,hp]
  | some b => simpa [fill,hp] using (h i b hp).symm

def Lit.free (p : Nat→Option Bool) : Lit→Option Nat
  | .constant _ => none
  | .coord i _ => if (p i).isNone then some i else none

def unique : List Nat → List Nat
  | [] => []
  | i::is => if i∈unique is then unique is else i::unique is

theorem unique_mem (is : List Nat) (i : Nat) : i∈unique is ↔ i∈is := by
  induction is generalizing i with
  | nil => simp [unique]
  | cons j js ih =>
    simp only [unique]
    split
    · rename_i hj
      have hj' := (ih j).mp hj
      rw [ih i,List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (he|hm)
        · subst i; exact hj'
        · exact hm
    · simp [ih]

def support (p : Nat→Option Bool) (out : List Lit) : List Nat :=
  unique (out.filterMap (Lit.free p))

theorem support_covers (p : Nat→Option Bool) (out : List Lit) (i : Nat) (s : Bool)
    (h : .coord i s ∈ out) (hi:p i=none) : i∈support p out := by
  apply (unique_mem _ _).mpr
  apply List.mem_filterMap.mpr
  exact ⟨_,h,by simp [Lit.free,hi]⟩

theorem image_eq (p : Nat→Option Bool) (out : List Lit) (x y : Nat→Bool)
    (h : ∀ i∈support p out,x i=y i) :
    out.map (Lit.val (fill p x)) = out.map (Lit.val (fill p y)) := by
  apply List.map_congr_left
  intro a ha
  cases a with
  | constant b => rfl
  | coord i s =>
    cases hp:p i with
    | none =>
      simp only [Lit.val,fill,hp,Option.getD_none]
      rw [h i (support_covers p out i s ha hp)]
    | some b => simp [Lit.val,fill,hp]

def setBit (x : Nat→Bool) (i : Nat) (b : Bool) : Nat→Bool :=
  fun j=>if j=i then b else x j

def assignments : List Nat→List (Nat→Bool)
  | [] => [fun _=>false]
  | i::is => (assignments is).map (fun x=>setBit x i false) ++
              (assignments is).map (fun x=>setBit x i true)

theorem assignments_complete (is : List Nat) (z : Nat→Bool) :
    ∃ a ∈ assignments is, ∀ i∈is,a i=z i := by
  induction is with
  | nil => exact ⟨fun _=>false,by simp [assignments],by simp⟩
  | cons i is ih =>
    obtain ⟨a,ha,hagree⟩:=ih
    refine ⟨setBit a i (z i),?_,?_⟩
    · cases h:z i with
      | false =>
        simp only [assignments,h,List.mem_append]
        exact Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)
      | true =>
        simp only [assignments,h,List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨a,ha,rfl⟩)
    · intro j hj
      by_cases he:j=i
      · subst j; simp [setBit]
      · simp [setBit,he]
        exact hagree j (by simpa [he] using hj)

theorem assignments_size (is : List Nat) :
    (assignments is).length=2^is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [assignments,ih,Nat.pow_succ]; omega

def outputs (p : Nat→Option Bool) (out : List Lit) : List (List Bool) :=
  (assignments (support p out)).map (fun a=>out.map (Lit.val (fill p a)))

theorem outputs_size (p : Nat→Option Bool) (out : List Lit) :
    (outputs p out).length=2^(support p out).length := by
  simp [outputs,assignments_size]

theorem outputs_contains (p : Nat→Option Bool) (out : List Lit) (z : Nat→Bool)
    (h : compatible p z) : out.map (Lit.val z) ∈ outputs p out := by
  obtain ⟨a,ha,hagree⟩:=assignments_complete (support p out) z
  refine List.mem_map.mpr ⟨a,ha,?_⟩
  rw [image_eq p out a z hagree,fill_compatible p z h]

/-- A single actual path's candidate output is a possibly different witness.
No inverse map from the output back to the original hidden word required. -/
theorem accept_if_covered (W : List Bool→Bool) (p : Nat→Option Bool)
    (out : List Lit) (z : Nat→Bool) (hp : compatible p z)
    (h : W (out.map (Lit.val z))=true) : (outputs p out).any W=true :=
  List.any_eq_true.mpr ⟨_,outputs_contains p out z hp,h⟩

theorem accept_verify (W : List Bool→Bool) (p : Nat→Option Bool)
    (out : List Lit) (h:(outputs p out).any W=true) :
    ∃ w,W w=true := by
  obtain ⟨w,_,hw⟩:=List.any_eq_true.mp h
  exact ⟨w,hw⟩

#print axioms flip_val
#print axioms fill_compatible
#print axioms unique_mem
#print axioms support_covers
#print axioms image_eq
#print axioms assignments_complete
#print axioms assignments_size
#print axioms outputs_size
#print axioms outputs_contains
#print axioms accept_if_covered
#print axioms accept_verify
end ATG.G2660
