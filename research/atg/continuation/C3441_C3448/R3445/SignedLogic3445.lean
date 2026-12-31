import Std
namespace SignedLogic3445
variable {E D F : Type} (legal : E → D → Prop) (marked sat : F → Prop)
variable (clock : E → D → F → Bool → Prop)
def Pos : Prop := ∃ e d, legal e d ∧ ∀ f, marked f →
  ((clock e d f true ∧ sat f) ∨ (clock e d f false ∧ ¬ sat f))
def Neg : Prop := ∀ e d, ∃ f v, legal e d →
  marked f ∧ ((v = true ∧ sat f ∧ ¬ clock e d f true) ∨
             (v = false ∧ ¬ sat f ∧ ¬ clock e d f false))
theorem exhibited_not (h : Neg legal marked sat clock) :
    ¬ Pos legal marked sat clock := by
  intro hd
  obtain ⟨e,d,hl,hall⟩ := hd
  obtain ⟨f,v,hv⟩ := h e d
  obtain ⟨hm,hs⟩ := hv hl
  rcases hs with ⟨_,hsat,hnot⟩ | ⟨_,hnsat,hnot⟩
  · rcases hall f hm with ⟨ht,_⟩|⟨_,hn⟩
    · exact hnot ht
    · exact hn hsat
  · rcases hall f hm with ⟨_,hs⟩|⟨ht,_⟩
    · exact hnsat hs
    · exact hnot ht

theorem classical_exhibited [Nonempty F] (h : ¬ Pos legal marked sat clock) :
    Neg legal marked sat clock := by
  classical
  intro e d
  by_cases hl : legal e d
  · have hn : ¬ ∀ f, marked f →
        ((clock e d f true ∧ sat f) ∨ (clock e d f false ∧ ¬ sat f)) := by
      intro hh; exact h ⟨e,d,hl,hh⟩
    have hh : ∃ f, marked f ∧ ¬
        ((clock e d f true ∧ sat f) ∨ (clock e d f false ∧ ¬ sat f)) := by
      apply Classical.byContradiction
      intro hno
      apply hn
      intro f hm
      apply Classical.byContradiction
      intro hb
      exact hno ⟨f,hm,hb⟩
    obtain ⟨f,hm,hn⟩ := hh
    by_cases hs : sat f
    · exact ⟨f,true,fun _ => ⟨hm,Or.inl ⟨rfl,hs,fun ht => hn (Or.inl ⟨ht,hs⟩)⟩⟩⟩
    · exact ⟨f,false,fun _ => ⟨hm,Or.inr ⟨rfl,hs,fun ht => hn (Or.inr ⟨ht,hs⟩)⟩⟩⟩
  · exact ⟨Classical.choice inferInstance,false,fun hleg => False.elim (hl hleg)⟩

theorem selected_terminal {e : E} {d : D} {f : F} {v : Bool}
    (h : (v=true ∧ sat f ∧ ¬ clock e d f true) ∨
         (v=false ∧ ¬ sat f ∧ ¬ clock e d f false))
    (ht : clock e d f v) : False := by
  rcases h with ⟨hv,_,hn⟩|⟨hv,_,hn⟩ <;> subst v <;> exact hn ht

#print axioms exhibited_not
#print axioms classical_exhibited
#print axioms selected_terminal
end SignedLogic3445
