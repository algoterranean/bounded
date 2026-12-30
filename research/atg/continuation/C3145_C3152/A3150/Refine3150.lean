import Std
namespace A3150

/-- Concrete descriptor supplies the complete legal successor list, not a
representative's successor list. -/
def has {H G : Type} {a c : Nat}
    (next : H → Fin a → List G) (lab : G → Fin c)
    (h : H) (i : Fin a) (t : Fin c) : Bool :=
  (next h i).any (fun g => lab g == t)

theorem has_iff {H G : Type} {a c : Nat}
    (next : H → Fin a → List G) (lab : G → Fin c)
    (h : H) (i : Fin a) (t : Fin c) :
    has next lab h i t = true ↔ ∃ g ∈ next h i, lab g=t := by
  simp [has, List.any_eq_true]

/-- Exact one-step signature. Observations include legality, terminal
status and actual emitted output. All action/next-class bits are retained. -/
def key {H G O : Type} {a c : Nat}
    (obs : H→O) (next : H→Fin a→List G) (lab : G→Fin c)
    (h : H) : O × (Fin a → Fin c → Bool) :=
  (obs h,has next lab h)

theorem key_exact {H G O : Type} {a c : Nat}
    (obs : H→O) (next : H→Fin a→List G) (lab : G→Fin c) (h k : H) :
    key obs next lab h = key obs next lab k ↔
    obs h=obs k ∧ ∀ i t,
      (∃ g∈next h i,lab g=t) ↔ (∃ g∈next k i,lab g=t) := by
  constructor
  · intro eq
    have eo := congrArg Prod.fst eq
    refine ⟨eo,?_⟩
    intro i t
    have eh := congrFun (congrFun (congrArg Prod.snd eq) i) t
    change has next lab h i t=has next lab k i t at eh
    rw [← has_iff,← has_iff,eh]
  · rintro ⟨eo,he⟩
    apply Prod.ext
    · exact eo
    · funext i t
      change has next lab h i t=has next lab k i t
      have hh := he i t
      rw [← has_iff,← has_iff] at hh
      cases a1: has next lab h i t <;> cases a2: has next lab k i t <;>
        simp_all

/-- A stable signature supplies the every-fiber legal transition lift. -/
theorem key_lift {H G O : Type} {a c : Nat}
    (obs : H→O) (next : H→Fin a→List G) (lab : G→Fin c)
    {h k : H} (eq : key obs next lab h=key obs next lab k)
    {i : Fin a} {g : G} (hg : g∈next h i) :
    ∃ g'∈next k i,lab g'=lab g :=
  ((key_exact obs next lab h k).mp eq).2 i (lab g) |>.mp ⟨g,hg,rfl⟩

/-- If q is any adequate partition and its next-state matches preserve lab,
then every q-fiber lies in a key-fiber. This proves the backward-stage
coarseness step, or the invariant in iterative partition refinement. -/
theorem key_coarsest {H G O Q R : Type} {a c : Nat}
    (obs : H→O) (next : H→Fin a→List G) (lab : G→Fin c)
    (q : H→Q) (r : G→R)
    (oq : ∀ h k,q h=q k→obs h=obs k)
    (lq : ∀ g g',r g=r g'→lab g=lab g')
    (lift : ∀ h k,q h=q k→∀ i g,g∈next h i→∃ g'∈next k i,r g=r g')
    {h k : H} (eq : q h=q k) : key obs next lab h=key obs next lab k := by
  apply (key_exact obs next lab h k).mpr
  refine ⟨oq h k eq,?_⟩
  intro i t
  constructor
  · rintro ⟨g,hg,eg⟩
    obtain ⟨u,hu,eu⟩:=lift h k eq i g hg
    exact ⟨u,hu,(lq g u eu).symm.trans eg⟩
  · rintro ⟨g,hg,eg⟩
    obtain ⟨u,hu,eu⟩:=lift k h eq.symm i g hg
    exact ⟨u,hu,(lq g u eu).symm.trans eg⟩

/-- Refinement retains known observations; old classes cannot be merged.
Any partition preserving old observations, legal labels and old successor
classes refines the new key. -/
theorem keeps_old {H : Type} {a c : Nat}
    (old : H→Fin c) (next : H→Fin a→List H) (h k : H)
    (equal : key old next old h=key old next old k) : old h=old k :=
  congrArg Prod.fst equal

/-- Class lists give actual witnesses to every advertised edge; taking
only a representative without equal keys need not work. -/
theorem representative_exact {H G O : Type} {a c : Nat}
    (obs : H→O) (next : H→Fin a→List G) (lab : G→Fin c)
    (rep : H→H) (agree : ∀ h,key obs next lab h=key obs next lab (rep h))
    (h : H) (i : Fin a) (t : Fin c) :
    has next lab (rep h) i t=true ↔ ∃ g∈next h i,lab g=t := by
  rw [has_iff]
  exact (((key_exact obs next lab h (rep h)).mp (agree h)).2 i t).symm

#print axioms has_iff
#print axioms key_exact
#print axioms key_lift
#print axioms key_coarsest
#print axioms keeps_old
#print axioms representative_exact
end A3150
