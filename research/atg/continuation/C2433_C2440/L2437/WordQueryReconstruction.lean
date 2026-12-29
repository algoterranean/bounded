import Std

namespace ATG.PaperII.WordQueryReconstruction2437

/-- Two ordinary bit queries separate the presence of a position from
    its value. This avoids treating a trailing zero as end of output. -/
def present (a : List Bool) (i : Nat) : Bool := decide (i < a.length)
def value (a : List Bool) (i : Nat) : Bool := a.getD i false
def answerRow (a : List Bool) (i : Nat) : List Bool :=
  if present a i then [value a i] else []

def reconstruct (b : Nat) (a : List Bool) : List Bool :=
  ((List.range b).map (answerRow a)).flatten

theorem reconstruct_prefix (b : Nat) (a : List Bool) :
    reconstruct b a = a.take b := by
  induction b with
  | zero => simp [reconstruct]
  | succ b ih =>
    rw [reconstruct,List.range_succ,List.map_append,List.flatten_append]
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
    change reconstruct b a ++ answerRow a b = a.take (b+1)
    rw [ih]
    by_cases h : b < a.length
    · rw [List.take_succ_eq_append_getElem h]
      simp [answerRow,present,h,value,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    · have h1 : a.length ≤ b := by omega
      have h2 : a.length ≤ b+1 := by omega
      rw [List.take_of_length_le h1,List.take_of_length_le h2]
      simp [answerRow,present,h]

theorem reconstruct_exact (b : Nat) (a : List Bool) (h : a.length ≤ b) :
    reconstruct b a = a := by
  rw [reconstruct_prefix,List.take_of_length_le h]

/-- Compiling the two bit predicates by actual fixed routines and
    scanning an explicit polynomial cap supplies the complete output.
    The compiler-preservation proof for physical table scan is separate. -/
theorem arbitrary_queries_exact (f : List Bool → List Bool)
    (P B : Nat → List Bool → Bool) (cap : List Bool → Nat)
    (hp : ∀ i x, P i x = present (f x) i)
    (hb : ∀ i x, B i x = value (f x) i)
    (hcap : ∀ x, (f x).length ≤ cap x + 1) :
    ∀ x, ((List.range (cap x+1)).map (fun i =>
      if P i x then [B i x] else [])).flatten = f x := by
  intro x
  simp only [hp,hb]
  exact reconstruct_exact _ _ (hcap x)

#print axioms reconstruct_prefix
#print axioms reconstruct_exact
#print axioms arbitrary_queries_exact
end ATG.PaperII.WordQueryReconstruction2437
