import PaperII
namespace ATG.PaperII.R2929

-- Actual literal namespace, abstract total assignment used to glue
-- incidence-decomposition subtrees and then restrict to original width.
abbrev Assignment := Nat→Bool
def hit (a : Assignment) (l : Literal) : Bool := a l.zeroBasedName == l.positive
def sat (a : Assignment) (c : List Literal) : Bool := c.any (hit a)
def agrees (a b : Assignment) (S : List Nat) : Prop :=
    ∀ i∈S, a i=b i
def merge (L : List Nat) (a b : Assignment) : Assignment :=
    fun i => if i∈L then a i else b i

theorem merge_left (L : List Nat) (a b : Assignment) :
    agrees (merge L a b) a L := by
  intro i hi
  simp [merge,hi]

theorem merge_right (L R : List Nat) (a b : Assignment)
    (h : ∀ i∈L, i∈R → a i=b i) :
    agrees (merge L a b) b R := by
  intro i hi
  by_cases hl : i∈L
  · simp [merge,hl,h i hl hi]
  · simp [merge,hl]

theorem sat_agree (a b : Assignment) (S : List Nat) (c : List Literal)
    (h : agrees a b S) (hc : ∀ l∈c,l.zeroBasedName∈S) :
    sat a c=sat b c := by
  induction c with
  | nil=>rfl
  | cons l c ih =>
    have h1 := h l.zeroBasedName (hc l (by simp))
    have h2 := ih (fun z hz => hc z (by simp [hz]))
    simp only [sat,List.any_cons,hit] at *
    rw [h1,h2]

theorem sat_append (a : Assignment) (c d : List Literal) :
    sat a (c++d) = (sat a c || sat a d) := by
  simp [sat,List.any_append]

theorem join_clause (L R : List Nat) (a b : Assignment)
    (h : ∀ i∈L,i∈R→a i=b i) (c d : List Literal)
    (hc : ∀ l∈c,l.zeroBasedName∈L) (hd : ∀ l∈d,l.zeroBasedName∈R) :
    sat (merge L a b) (c++d) = (sat a c || sat b d) := by
  rw [sat_append,sat_agree _ _ L _ (merge_left L a b) hc,
    sat_agree _ _ R _ (merge_right L R a b h) hd]

theorem flag_merge (a b c : Bool) : (a || b) || c = a || (b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem raw_hit (a : Word) (l : Literal) (h : l.zeroBasedName<a.length) :
    hit (fun i=>a.getD i false) l = litTrue a l := by
  simp [hit,litTrue,List.getD_eq_getElem?_getD,h]

theorem raw_sat (a : Word) (c : List Literal)
    (h : ∀ l∈c,l.zeroBasedName<a.length) :
    sat (fun i=>a.getD i false) c = c.any (litTrue a) := by
  induction c with
  | nil=>rfl
  | cons l c ih =>
    simp only [sat,List.any_cons] at *
    rw [raw_hit a l (h l (by simp)),ih (fun l hl=>h l (by simp [hl]))]

#print axioms merge_left
#print axioms merge_right
#print axioms sat_agree
#print axioms sat_append
#print axioms join_clause
#print axioms flag_merge
#print axioms raw_hit
#print axioms raw_sat
end ATG.PaperII.R2929
