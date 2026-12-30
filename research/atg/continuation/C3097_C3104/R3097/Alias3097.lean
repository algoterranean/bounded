import Std
namespace Alias3097
abbrev Lit := Nat × Bool
abbrev CNF := List (List Lit)
def H (b : Bool) : List Lit := [(0,b),(0,!b)]
def headers (hs : List Bool) : CNF := hs.map H
def CWidth (c : List Lit) : Nat := c.foldr (fun l k => max (l.1+1) k) 0
def Width (F : CNF) : Nat := F.foldr (fun c k => max (CWidth c) k) 0
def Sat (F : CNF) (w : List Bool) : Prop :=
  ∀ c ∈ F, ∃ l ∈ c, w[l.1]? = some l.2

theorem width_append (F G : CNF) : Width (F++G) = max (Width F) (Width G) := by
  induction F with
  | nil => simp [Width]
  | cons c cs ih =>
    simp only [List.cons_append,Width,List.foldr_cons] at *
    rw [ih,Nat.max_assoc]

theorem header_width (hs : List Bool) :
    Width (headers hs) = if hs.isEmpty then 0 else 1 := by
  induction hs with
  | nil => rfl
  | cons b bs ih =>
    simp [headers,Width,CWidth,H] at *
    rw [ih]
    cases bs <;> simp

theorem literal_bound {c : List Lit} {l : Lit} (h : l ∈ c) : l.1 < CWidth c := by
  induction c with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    simp only [CWidth,List.foldr_cons] at *
    cases h with
    | inl he => subst a; omega
    | inr hh => have := ih hh; omega

theorem clause_bound {F : CNF} {c : List Lit} (h : c ∈ F) : CWidth c ≤ Width F := by
  induction F with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    simp only [Width,List.foldr_cons] at *
    cases h with
    | inl he => subst a; omega
    | inr hh => have := ih hh; omega

theorem taut_header_true (b : Bool) {w : List Bool} (hn : w≠[]) :
    ∃ l ∈ H b, w[l.1]? = some l.2 := by
  cases w with
  | nil => contradiction
  | cons x xs =>
    cases b <;> cases x <;> simp [H]

theorem project_header (hs : List Bool) (F : CNF) (w : List Bool)
    (sat : Sat (headers hs ++ F) w) : Sat F (w.take (Width F)) := by
  intro c hc
  obtain ⟨l,hl,hw⟩ := sat c (List.mem_append_right _ hc)
  have hi : l.1 < Width F := Nat.lt_of_lt_of_le (literal_bound hl) (clause_bound hc)
  refine ⟨l,hl,?_⟩
  simpa [List.getElem?_take,hi] using hw

theorem lift_header (hs : List Bool) (F : CNF) (z : List Bool)
    (hz : z.length=Width F) (sat : Sat F z) :
    let n := Width (headers hs ++ F)
    let w := z ++ List.replicate (n-z.length) false
    w.length=n ∧ Sat (headers hs ++ F) w := by
  dsimp
  have hw : Width F ≤ Width (headers hs ++ F) := by rw [width_append]; omega
  constructor
  · simp; omega
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
      apply taut_header_true
      have hhs : hs ≠ [] := by intro he; simp [headers,he] at hc
      have hw1 : 1≤Width (headers hs ++ F) := by
        rw [width_append,header_width]; cases hs <;> simp_all <;> omega
      intro he
      have he' := congrArg List.length he
      simp [List.length_append,List.length_replicate,hz] at he'
      omega
    · obtain ⟨l,hl,hv⟩ := sat c hc
      have hi : l.1 < z.length := by rw [hz]; exact Nat.lt_of_lt_of_le (literal_bound hl) (clause_bound hc)
      exact ⟨l,hl,by simpa [List.getElem?_append,hi] using hv⟩

#print axioms width_append
#print axioms header_width
#print axioms literal_bound
#print axioms clause_bound
#print axioms project_header
#print axioms lift_header
end Alias3097
