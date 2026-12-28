import Lean
namespace ResourceFollowup.Guarded

universe u
abbrev Formula (W : Type u) := W → Prop
abbrev Theory (W : Type u) := Formula W → Prop
variable {W : Type u}

def Incl (A B : Theory W) : Prop := ∀ f, A f → B f
def Model (T : Theory W) (w : W) : Prop := ∀ f, T f → f w
def Cn (T : Theory W) : Theory W := fun f => ∀ w, Model T w → f w
def Closed (T : Theory W) : Prop := Incl (Cn T) T
def add (T : Theory W) (g : Formula W) : Theory W := fun f => T f ∨ f = g
def neg (g : Formula W) : Formula W := fun w => ¬g w
def guard (g f : Formula W) : Formula W := fun w => g w ∨ f w
def top (B : Theory W) (g : Formula W) : Theory W := Cn (add B g)
def extendNeg (T : Theory W) (g : Formula W) : Theory W := Cn (add T (neg g))
def restrict (B : Theory W) (g : Formula W) (S : Theory W) : Theory W :=
  fun f => top B g f ∧ S f

theorem cn_contains (T : Theory W) : Incl T (Cn T) := by
  intro f hf w hw
  exact hw f hf

theorem cn_mono {T S : Theory W} (h : Incl T S) : Incl (Cn T) (Cn S) := by
  intro f hf w hw
  exact hf w (fun psi hp => hw psi (h psi hp))

theorem cn_closed (T : Theory W) : Closed (Cn T) := by
  intro f hf w hw
  apply hf w
  intro psi hp
  exact hp w hw

theorem top_of_contains {B T : Theory W} {g : Formula W}
    (ht : Closed T) (hb : Incl B T) (hg : T g) : Incl (top B g) T := by
  intro f hf
  apply ht f
  intro w hw
  apply hf w
  intro psi hpsi
  rcases hpsi with h | h
  · exact hw psi (hb psi h)
  · subst psi
    exact hw g hg

theorem guard_top (B : Theory W) (g f : Formula W) :
    top B g (guard g f) := by
  intro w hw
  exact Or.inl (hw g (Or.inr rfl))

theorem restrict_extend {B T : Theory W} {g : Formula W}
    (hclosed : Closed T) (hbase : Incl B T) (htop : Incl T (top B g)) :
    restrict B g (extendNeg T g) = T := by
  classical
  funext f
  apply propext
  constructor
  · rintro ⟨hf, hn⟩
    apply hclosed f
    intro w hw
    by_cases hg : g w
    · apply hf w
      intro psi hpsi
      rcases hpsi with h | h
      · exact hw psi (hbase psi h)
      · subst psi
        exact hg
    · apply hn w
      intro psi hpsi
      rcases hpsi with h | h
      · exact hw psi h
      · subst psi
        exact hg
  · intro hf
    refine ⟨htop f hf, ?_⟩
    intro w hw
    exact hw f (Or.inl hf)

theorem guard_iff {B S : Theory W} {g f : Formula W}
    (hclosed : Closed S) (hneg : S (neg g)) :
    restrict B g S (guard g f) ↔ S f := by
  constructor
  · intro h
    apply hclosed f
    intro w hw
    rcases hw _ h.2 with htrue | htrue
    · exact False.elim (hw (neg g) hneg htrue)
    · exact htrue
  · intro hf
    refine ⟨guard_top B g f, ?_⟩
    apply hclosed (guard g f)
    intro w hw
    exact Or.inr (hw f hf)

theorem extend_restrict {B S : Theory W} {g : Formula W}
    (hclosed : Closed S) (hneg : S (neg g)) :
    extendNeg (restrict B g S) g = S := by
  funext f
  apply propext
  constructor
  · intro hf
    apply hclosed f
    intro w hw
    apply hf w
    intro psi hpsi
    rcases hpsi with h | h
    · exact hw psi h.2
    · subst psi
      exact hw (neg g) hneg
  · intro hf
    have hg : restrict B g S (guard g f) :=
      (guard_iff hclosed hneg).mpr hf
    intro w hw
    rcases hw (guard g f) (Or.inl hg) with htrue | htrue
    · exact False.elim (hw (neg g) (Or.inr rfl) htrue)
    · exact htrue

theorem restrict_contains_base {B S : Theory W} {g : Formula W}
    (hb : Incl B S) : Incl B (restrict B g S) := by
  intro f hf
  refine ⟨?_, hb f hf⟩
  exact cn_contains (add B g) f (Or.inl hf)

theorem restrict_maximal {B S T : Theory W} {g : Formula W}
    (hsclosed : Closed S) (hnegative : S (neg g))
    (hsB : Incl B S)
    (hcomplete : ∀ f : Formula W, S f ∨ S (neg f))
    (htclosed : Closed T)
    (ht : Incl (restrict B g S) T)
    (hTtop : Incl T (top B g))
    (hf : ∃ f, T f ∧ ¬ restrict B g S f) :
    T = top B g := by
  classical
  obtain ⟨f, hTf, hnot⟩ := hf
  have hnf : ¬ S f := fun hs => hnot ⟨hTtop f hTf, hs⟩
  have hSnf : S (neg f) := (hcomplete f).resolve_left hnf
  have hg : T g := by
    have hGuard : T (guard g (neg f)) :=
      ht _ ((guard_iff hsclosed hnegative).mpr hSnf)
    apply htclosed g
    intro w hw
    rcases hw _ hGuard with htrue | hfalse
    · exact htrue
    · exact False.elim (hfalse (hw f hTf))
  have hbaseT : Incl B T := fun psi hpsi =>
    ht psi (restrict_contains_base (g := g) hsB psi hpsi)
  have hback := top_of_contains htclosed hbaseT hg
  funext psi
  exact propext ⟨hTtop psi, hback psi⟩

theorem guard_synergy {B C D : Theory W} {g f : Formula W}
    (hc : Closed C) (hd : Closed D) (hcn : C (neg g)) (hdn : D (neg g))
    (hcf : C f) (hdf : D (neg f)) :
    Cn (fun psi => restrict B g C psi ∨ restrict B g D psi) g := by
  intro w hw
  have h1 : g w ∨ f w := hw _ (Or.inl ((guard_iff hc hcn).mpr hcf))
  have h2 : g w ∨ ¬f w := hw _ (Or.inr ((guard_iff hd hdn).mpr hdf))
  rcases h1 with hg | hf
  · exact hg
  rcases h2 with hg | hnf
  · exact hg
  · exact False.elim (hnf hf)

/-- Decode the upper endpoint, not only the countertheory, from the
restricted theory by the opposite guard. -/
theorem endpoint_guard_iff {B S : Theory W} {g f : Formula W}
    (hclosed : Closed S) (hneg : S (neg g)) :
    restrict B g S (guard (neg g) f) ↔ top B g f := by
  constructor
  · intro hf w hw
    have hg : g w := hw g (Or.inr rfl)
    rcases hf.1 w hw with htrue | htrue
    · exact False.elim (htrue hg)
    · exact htrue
  · intro hf
    refine ⟨?_, ?_⟩
    · intro w hw
      exact Or.inr (hf w hw)
    · apply hclosed (guard (neg g) f)
      intro w hw
      exact Or.inl (hw (neg g) hneg)

theorem guard_synergy_top {B C D : Theory W} {g f : Formula W}
    (hc : Closed C) (hd : Closed D) (hcn : C (neg g)) (hdn : D (neg g))
    (hcB : Incl B C) (hdB : Incl B D)
    (hcf : C f) (hdf : D (neg f)) :
    Cn (fun psi => restrict B g C psi ∨ restrict B g D psi) = top B g := by
  let U := fun psi => restrict B g C psi ∨ restrict B g D psi
  have hUT : Incl U (top B g) := by
    intro psi h
    rcases h with h | h
    · exact h.1
    · exact h.1
  have hUbase : Incl B (Cn U) := by
    intro psi h
    apply cn_contains U psi
    exact Or.inl (restrict_contains_base (g := g) hcB psi h)
  have hg : Cn U g := guard_synergy hc hd hcn hdn hcf hdf
  have hforward : Incl (Cn U) (top B g) :=
    fun psi h => cn_closed (add B g) psi (cn_mono hUT psi h)
  have hback := top_of_contains (B := B) (g := g) (cn_closed U) hUbase hg
  funext psi
  exact propext ⟨hforward psi, hback psi⟩

#print axioms endpoint_guard_iff
#print axioms guard_synergy_top
#print axioms restrict_extend
#print axioms guard_iff
#print axioms extend_restrict
#print axioms restrict_maximal
#print axioms guard_synergy
end ResourceFollowup.Guarded
