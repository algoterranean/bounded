import Std

namespace L1668

variable {E D F R A : Type}
variable (legal : E → D → Prop) (marked : F → Prop)
variable (Y N : E → D → F → R → Prop) (Val : F → A → Prop)

def Total : Prop :=
  ∃ e d, legal e d ∧ ∀ f, marked f → ∃ r,
    (Y e d f r ∧ ∃ a, Val f a) ∨ (N e d f r ∧ ∀ a, ¬Val f a)

def Challenge : Prop :=
  ∃ e d, legal e d ∧ ∀ f a, marked f → ∃ r v,
    (Y e d f r ∧ Val f v) ∨ (N e d f r ∧ ¬Val f a)

/-- Same physical code, degree and raw input cannot have both first signs.
No record witness or SAT oracle is constructed from an existential proof. -/
theorem total_iff_challenge
    (unique : ∀ e d f r s, Y e d f r → N e d f s → False)
    (dummy : A) :
    Total legal marked Y N Val ↔ Challenge legal marked Y N Val := by
  constructor
  · rintro ⟨e,d,hl,h⟩
    refine ⟨e,d,hl,?_⟩
    intro f a hm
    obtain ⟨r,hr⟩ := h f hm
    rcases hr with ⟨hy,v,hv⟩|⟨hn,hall⟩
    · exact ⟨r,v,Or.inl ⟨hy,hv⟩⟩
    · exact ⟨r,dummy,Or.inr ⟨hn,hall a⟩⟩
  · rintro ⟨e,d,hl,h⟩
    refine ⟨e,d,hl,?_⟩
    intro f hm
    obtain ⟨r,v,hr⟩ := h f dummy hm
    rcases hr with ⟨hy,hv⟩|⟨hn,_⟩
    · exact ⟨r,Or.inl ⟨hy,v,hv⟩⟩
    · refine ⟨r,Or.inr ⟨hn,?_⟩⟩
      intro a ha
      obtain ⟨s,b,hs⟩ := h f a hm
      rcases hs with ⟨hy,_⟩|⟨_,hna⟩
      · exact unique e d f s r hy hn
      · exact hna ha

variable {P : Type}
variable (pack : R → A → P) (getR : P → R) (getA : P → A)

def PackedChallenge : Prop :=
  ∃ e d, legal e d ∧ ∀ f a, ∃ p,
    (¬marked f) ∨ (Y e d f (getR p) ∧ Val f (getA p)) ∨
      (N e d f (getR p) ∧ ¬Val f a)

theorem packed_iff_challenge
    (hR : ∀ r a, getR (pack r a)=r) (hA : ∀ r a, getA (pack r a)=a)
    (dummy : P) :
    Challenge legal marked Y N Val ↔ PackedChallenge legal marked Y N Val getR getA := by
  classical
  constructor
  · rintro ⟨e,d,hl,h⟩
    refine ⟨e,d,hl,?_⟩
    intro f a
    by_cases hm : marked f
    · obtain ⟨r,v,hr⟩ := h f a hm
      refine ⟨pack r v,Or.inr ?_⟩
      simpa [hR,hA] using hr
    · exact ⟨dummy,Or.inl hm⟩
  · rintro ⟨e,d,hl,h⟩
    refine ⟨e,d,hl,?_⟩
    intro f a hm
    obtain ⟨p,hp⟩ := h f a
    rcases hp with hn|hr
    · exact False.elim (hn hm)
    · exact ⟨getR p,getA p,hr⟩

variable {U : Type} (len : U → D)

/-- No global number→unary materialization axiom. On this one fixed
marked input the totality premise itself supplies explicit fuel. -/
theorem length_degree_iff
    (f0 : F) (hm0 : marked f0)
    (fuel : ∀ e d f r, Y e d f r ∨ N e d f r → ∃ u, len u=d) :
    Total legal marked Y N Val ↔
      Total (fun e u => legal e (len u)) marked
        (fun e u f r => Y e (len u) f r)
        (fun e u f r => N e (len u) f r) Val := by
  constructor
  · rintro ⟨e,d,hl,h⟩
    obtain ⟨r,hr⟩ := h f0 hm0
    have ht : Y e d f0 r ∨ N e d f0 r := by
      rcases hr with ⟨hy,_⟩|⟨hn,_⟩
      · exact Or.inl hy
      · exact Or.inr hn
    obtain ⟨u,hu⟩ := fuel e d f0 r ht
    exact ⟨e,u,by simpa [hu] using hl, by simpa [hu] using h⟩
  · rintro ⟨e,u,hl,h⟩
    exact ⟨e,len u,hl,h⟩

#print axioms total_iff_challenge
#print axioms packed_iff_challenge
#print axioms length_degree_iff
end L1668
