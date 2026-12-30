import Std
namespace R2865
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
def InSide (side : Nat → Nat) (j : Nat) (c : Clause) : Prop :=
  ∀ l ∈ c, side l.1 = j
def resolve (a b : Clause) (v : Nat) : Clause :=
  (a.filter (· != (v,true))) ++ (b.filter (· != (v,false)))
theorem resolve_side {side : Nat → Nat} {j : Nat} {a b : Clause} {v : Nat}
    (ha : InSide side j a) (hb : InSide side j b) :
    InSide side j (resolve a b v) := by
  intro l hl
  simp only [resolve,List.mem_append,List.mem_filter] at hl
  rcases hl with h|h
  · exact ha l h.1
  · exact hb l h.1
theorem pivot_side {side : Nat → Nat} {i j : Nat} {a b : Clause} {v : Nat}
    (ha : InSide side i a) (hb : InSide side j b)
    (hp : (v,true) ∈ a) (hn : (v,false) ∈ b) : i=j :=
  (ha (v,true) hp).symm.trans (hb (v,false) hn)

-- Arbitrarily many disjoint CNF components, literal pivot resolution.
inductive Derives (A : Nat → List Clause) : Clause → Prop where
  | ax {i : Nat} {c : Clause} : c ∈ A i → Derives A c
  | step {a b : Clause} {v : Nat} :
      Derives A a → Derives A b →
      (v,true) ∈ a → (v,false) ∈ b → Derives A (resolve a b v)
def only (A : Nat → List Clause) (i : Nat) : Nat → List Clause :=
  fun j => if i=j then A i else []
theorem isolate_deriv {A : Nat → List Clause} {side : Nat → Nat}
    (h : ∀ j c,c∈A j→InSide side j c) {c : Clause} (d : Derives A c) :
    ∃ i,InSide side i c ∧ Derives (only A i) c := by
  induction d with
  | @ax i c hc =>
    exact ⟨i,h i c hc,.ax (i:=i) (by simpa [only] using hc)⟩
  | step da db hp hn iha ihb =>
    obtain ⟨i,hi,ha⟩:=iha
    obtain ⟨j,hj,hb⟩:=ihb
    have he:=pivot_side hi hj hp hn
    subst j
    exact ⟨i,resolve_side hi hj,.step ha hb hp hn⟩

theorem isolate_empty {A : Nat → List Clause} {side : Nat → Nat}
    (h : ∀ j c,c∈A j→InSide side j c) (d : Derives A []) :
    ∃ i,Derives (only A i) [] := by
  obtain ⟨i,_,hi⟩:=isolate_deriv h d
  exact ⟨i,hi⟩

def Satisfies (w : Nat→Bool) (c : Clause) : Prop :=
    ∃ l∈c,w l.1=l.2
theorem resolution_sound {w : Nat→Bool} {a b : Clause} {v : Nat}
    (ha : Satisfies w a) (hb : Satisfies w b) :
    Satisfies w (resolve a b v) := by
  obtain ⟨la,hla,hta⟩:=ha
  obtain ⟨lb,hlb,htb⟩:=hb
  by_cases h : la=(v,true)
  · have hv : w v=true := by simpa [h] using hta
    refine ⟨lb,?_,htb⟩
    simp only [resolve,List.mem_append,List.mem_filter]
    right
    refine ⟨hlb,?_⟩
    by_cases hh : lb=(v,false)
    · have hv' : w v=false := by simpa [hh] using htb
      simp [hv] at hv'
    · simpa using hh
  · refine ⟨la,?_,hta⟩
    simp only [resolve,List.mem_append,List.mem_filter]
    exact Or.inl ⟨hla,by simpa using h⟩

theorem derivation_sound {A : Nat→List Clause} {c : Clause}
    {w : Nat→Bool} (h : ∀ j c,c∈A j→Satisfies w c)
    (d : Derives A c) : Satisfies w c := by
  induction d with
  | ax ha=>exact h _ _ ha
  | step _ _ _ _ ih1 ih2=>exact resolution_sound ih1 ih2

theorem some_side_unsat {A : Nat→List Clause} {side : Nat→Nat}
    (h : ∀ j c,c∈A j→InSide side j c) (d : Derives A []) :
    ∃ i,∀ w : Nat→Bool,¬∀ c∈A i,Satisfies w c := by
  obtain ⟨i,hi⟩:=isolate_empty h d
  refine ⟨i,?_⟩
  intro w hw
  have hside : ∀ j c,c∈only A i j→Satisfies w c := by
    intro j c hj
    by_cases hh:i=j
    · subst j
      exact hw c (by simpa [only] using hj)
    · simp [only,hh] at hj
  obtain ⟨l,hl,_⟩:=derivation_sound hside hi
  simp at hl

#print axioms resolution_sound
#print axioms derivation_sound
#print axioms some_side_unsat

-- Well-defined frontier logic, independent of existence of any solution.
abbrev Prefix := List Bool
def live (A : Prefix → Prop) (p : Prefix) : Prop :=
  ∃ x,A x ∧ p=x.take p.length
def cover (A : Prefix → Prop) (l : Nat) (P : List Prefix) : Prop :=
  ∀ x,A x→x.take l∈P

theorem erase_infeasible {A : Prefix→Prop} {P : List Prefix} {l : Nat}
    {p : Prefix} (hc : cover A l P) (hlen : p.length=l)
    (hdead : ¬live A p) : cover A l (P.erase p) := by
  intro x hx
  have hm := hc x hx
  have hne : x.take l≠p := by
    intro he
    exact hdead ⟨x,hx,by simpa [hlen] using he.symm⟩
  exact (List.mem_erase_of_ne hne).mpr hm

def expand (P : List Prefix) : List Prefix :=
  P.flatMap (fun p=>[p++[false],p++[true]])

theorem expand_cover {A : Prefix→Prop} {P : List Prefix} {l : Nat}
    (hc : cover A l P) (hwidth : ∀ x,A x→l<x.length) :
    cover A (l+1) (expand P) := by
  intro x hx
  have hm:=hc x hx
  have hb : x.take (l+1) = x.take l ++ [x[l]'(hwidth x hx)] := by
    rw [List.take_succ_eq_append_getElem (hwidth x hx)]
  rw [hb]
  simp only [expand,List.mem_flatMap]
  refine ⟨x.take l,hm,?_⟩
  cases x[l]'(hwidth x hx) <;> simp

theorem initial_cover (A : Prefix→Prop) : cover A 0 [[]] := by
  intro x hx
  simp

theorem final_cover {A : Prefix→Prop} {P : List Prefix} {m : Nat}
    (hwidth : ∀ x,A x→x.length=m) (hc : cover A m P) :
    ∀ x,A x→x∈P := by
  intro x hx
  have h:=hc x hx
  simpa [←hwidth x hx] using h

-- Executable bounded frontier contraction with an externally checked
-- infeasible-prefix choice function; only the selector/DAG proof
-- adapter, not this finite recursion, is external.
def shrink (K : Nat) (choose : List Prefix → Prefix) (P : List Prefix) : List Prefix :=
  if P.length≤K then P else
    let p:=choose P
    if hp:p∈P then shrink K choose (P.erase p) else P
termination_by P.length
decreasing_by
  rw [List.length_erase_of_mem hp]
  have hp0 := List.length_pos_of_mem hp
  omega

theorem shrink_correct {A : Prefix→Prop} {l K : Nat}
    (choose : List Prefix → Prefix)
    (hc : ∀ P, (∀ p∈P,p.length=l)→K<P.length→
       choose P ∈ P ∧ ¬live A (choose P)) :
    ∀ P, (∀ p∈P,p.length=l) → cover A l P →
      (shrink K choose P).length≤K ∧ cover A l (shrink K choose P) := by
  intro P
  induction P using (measure List.length).wf.induction with
  | h P ih =>
    intro hl hv
    rw [shrink]
    split
    · rename_i h
      exact ⟨h,hv⟩
    · rename_i h
      have hgt : K<P.length := by omega
      obtain ⟨hm,hd⟩:=hc P hl hgt
      simp only [hm,dif_pos]
      have hlt : (P.erase (choose P)).length < P.length := by
        rw [List.length_erase_of_mem hm]
        have hp := List.length_pos_of_mem hm
        omega
      exact ih (P.erase (choose P)) hlt
        (fun p hp=>hl p (List.mem_of_mem_erase hp))
        (erase_infeasible hv (hl _ hm) hd)

#print axioms shrink_correct
#print axioms resolve_side
#print axioms pivot_side
#print axioms isolate_deriv
#print axioms isolate_empty
#print axioms erase_infeasible
#print axioms expand_cover
#print axioms initial_cover
#print axioms final_cover
end R2865
