import Std
namespace A3150

/-- Exact first-occurrence ID for a paid finite list of signatures. -/
def first {K : Type} [DecidableEq K] (k : K) : List K → Option Nat
  | [] => none
  | x::xs => if k=x then some 0 else (first k xs).map Nat.succ

theorem first_hit {K : Type} [DecidableEq K] (k : K) (ks : List K) :
    k∈ks → ∃ i,first k ks=some i := by
  induction ks with
  | nil=>simp
  | cons x xs ih=>
    intro h
    by_cases he:k=x
    · exact ⟨0,by simp [first,he]⟩
    · have hm:k∈xs:=by simpa [he] using h
      obtain ⟨i,hi⟩:=ih hm
      exact ⟨i+1,by simp [first,he,hi,Nat.succ_eq_add_one]⟩

theorem first_sound {K : Type} [DecidableEq K] (k : K) (ks : List K) (i : Nat) :
    first k ks=some i → ks[i]?=some k := by
  induction ks generalizing i with
  | nil=>simp [first]
  | cons x xs ih=>
    intro h
    by_cases he:k=x
    · simp [first,he] at h
      subst i
      simp [he]
    · cases hk:first k xs with
      | none=>simp [first,he,hk] at h
      | some j=>
        have h2 := ih j hk
        simp [first,he,hk] at h
        subst i
        simpa using h2

theorem first_eq_iff {K : Type} [DecidableEq K] (k l : K) (ks : List K)
    (hk:k∈ks) : first k ks=first l ks ↔ k=l := by
  constructor
  · intro h
    obtain ⟨i,hi⟩:=first_hit k ks hk
    have h1:=first_sound k ks i hi
    have h2:=first_sound l ks i (h.symm.trans hi)
    exact Option.some.inj (h1.symm.trans h2)
  · intro he;rw [he]

#print axioms first_hit
#print axioms first_sound
#print axioms first_eq_iff
end A3150
