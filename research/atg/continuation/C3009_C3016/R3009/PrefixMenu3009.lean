import Std
namespace R3009
def Prefix (p w : List Bool) : Prop := ∃ t,w=p++t
def covered (front : List (List Bool)) (w : List Bool) : Prop :=
    ∃ p ∈ front, Prefix p w

def extend (front : List (List Bool)) : List (List Bool) :=
    front.flatMap fun p => [p++[false],p++[true]]

theorem extend_count (front : List (List Bool)) :
    (extend front).length = 2*front.length := by
  induction front <;> simp_all [extend] <;> omega

theorem expand_cover {front : List (List Bool)} {w : List Bool}
    (h : covered front w) (short : ∀ p∈front,p.length<w.length) :
    covered (extend front) w := by
  obtain ⟨p,hp,t,he⟩ := h
  cases t with
  | nil =>
    have hh := short p hp
    simp [he] at hh
  | cons b t =>
    refine ⟨p++[b],?_,t,?_⟩
    · unfold extend
      apply List.mem_flatMap.mpr
      refine ⟨p,hp,?_⟩
      cases b <;> simp
    · simp [he,List.append_assoc]

theorem remove_safe (V : List Bool→Prop) {front : List (List Bool)}
    {bad : List Bool} (no : ∀ w,V w→¬Prefix bad w)
    {w : List Bool} (hw : V w) (h : covered front w) :
    covered (front.filter (fun p => decide (p≠bad))) w := by
  obtain ⟨p,hp,hpre⟩ := h
  have hn : p≠bad := by
    intro he; subst p; exact no w hw hpre
  exact ⟨p,by simp [hp,hn],hpre⟩

theorem full_cover_exact {front : List (List Bool)} {w : List Bool}
    (h : covered front w) (full : ∀ p∈front,p.length=w.length) :
    w∈front := by
  obtain ⟨p,hp,t,he⟩ := h
  have hl := full p hp
  have ht : t.length=0 := by rw [he,List.length_append] at hl; omega
  have hz : t=[] := List.length_eq_zero_iff.mp ht
  simpa [he,hz] using hp

theorem prune_budget {K expanded kept removed : Nat}
    (h : expanded≤2*K) (endh : kept=K) (size : expanded=kept+removed) :
    removed≤K := by omega

#print axioms extend_count
#print axioms expand_cover
#print axioms remove_safe
#print axioms full_cover_exact
#print axioms prune_budget
end R3009
