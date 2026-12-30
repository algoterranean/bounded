import Std
namespace A3142

inductive Path {H A : Type} (step : H→A→H→Prop) : H→List A→H→Prop
  | nil (h) : Path step h [] h
  | cons {h u v a ws} : step h a u → Path step u ws v → Path step h (a::ws) v

/-- Forward simulation covers actual legal outputs. -/
theorem project_path {H S A : Type} (actual : H→A→H→Prop)
    (abstractStep : S→A→S→Prop) (sigma : H→S)
    (forward : ∀ h a h',actual h a h'→abstractStep (sigma h) a (sigma h'))
    {h h' : H} {ws : List A} (hp : Path actual h ws h') :
    Path abstractStep (sigma h) ws (sigma h') := by
  induction hp with
  | nil h=>exact Path.nil _
  | cons he hr ih=>exact Path.cons (forward _ _ _ he) ih

/-- Every-fiber path lift, strictly stronger than existence of one
    chosen representative with the desired continuation. -/
theorem lift_path {H S A : Type} (actual : H→A→H→Prop)
    (abstractStep : S→A→S→Prop) (sigma : H→S)
    (back : ∀ h a s',abstractStep (sigma h) a s'→∃ h',actual h a h' ∧ sigma h'=s')
    {s t : S} {ws : List A} (hp : Path abstractStep s ws t)
    (h : H) (he : sigma h=s) :
    ∃ h',Path actual h ws h' ∧ sigma h'=t := by
  induction hp generalizing h with
  | nil s=>exact ⟨h,Path.nil _,he⟩
  | @cons s u v a ws hs hr ih=>
    have hh:abstractStep (sigma h) a u:=by rw [he];exact hs
    obtain ⟨h1,h1step,h1sum⟩:=back h a u hh
    obtain ⟨h2,h2path,h2sum⟩:=ih h1 h1sum
    exact ⟨h2,Path.cons h1step h2path,h2sum⟩

theorem exact_summary_paths {H S A : Type} (actual : H→A→H→Prop)
    (abstractStep : S→A→S→Prop) (sigma : H→S)
    (forward : ∀ h a h',actual h a h'→abstractStep (sigma h) a (sigma h'))
    (back : ∀ h a s',abstractStep (sigma h) a s'→∃ h',actual h a h' ∧ sigma h'=s')
    (h : H) (ws : List A) (s' : S) :
    (∃ h',Path actual h ws h' ∧ sigma h'=s') ↔ Path abstractStep (sigma h) ws s' := by
  constructor
  · rintro ⟨h',hp,he⟩
    rw [← he]
    exact project_path actual abstractStep sigma forward hp
  · intro hp
    exact lift_path actual abstractStep sigma back hp h rfl

def RepStep {H S A : Type} (actual : H→A→H→Prop) (sigma : H→S)
    (representative : S→H) (s : S) (a : A) (t : S) : Prop :=
  ∃ h',actual (representative s) a h' ∧ sigma h'=t

/-- Right inverse permits choosing the representative, but only actual
    fiber-congruence makes its continuation relation well defined. -/
theorem representative_bisim {H S A : Type}
    (actual : H→A→H→Prop) (sigma : H→S) (rep : S→H)
    (rightInverse : ∀ s,sigma (rep s)=s)
    (congr : ∀ h g,sigma h=sigma g→∀ a t,
      (∃ h',actual h a h' ∧ sigma h'=t) ↔
      (∃ g',actual g a g' ∧ sigma g'=t)) :
    (∀ h a h',actual h a h'→RepStep actual sigma rep (sigma h) a (sigma h')) ∧
    (∀ h a t,RepStep actual sigma rep (sigma h) a t→
      ∃ h',actual h a h' ∧ sigma h'=t) := by
  have hf : ∀ h,sigma h=sigma (rep (sigma h)) := by intro h;rw [rightInverse]
  constructor
  · intro h a h' he
    exact (congr h (rep (sigma h)) (hf h) a (sigma h')).mp ⟨h',he,rfl⟩
  · intro h a t he
    exact (congr h (rep (sigma h)) (hf h) a t).mpr he

/-- Counterexample: representative right inverse alone does not lift
    a legal continuation from another concrete member of the fiber. -/
def hiddenStep (h : Bool) (_ : Unit) (h' : Bool) : Prop := h=false ∧ h'=false
def hiddenSigma (_ : Bool) : Unit := ()
def hiddenRep (_ : Unit) : Bool := false

theorem right_inverse_not_enough :
    (∀ s,hiddenSigma (hiddenRep s)=s) ∧
    RepStep hiddenStep hiddenSigma hiddenRep () () () ∧
    ¬∃ h',hiddenStep true () h' ∧ hiddenSigma h'=() := by
  refine ⟨?_,⟨false,⟨rfl,rfl⟩,rfl⟩,?_⟩
  · intro s;cases s;rfl
  · rintro ⟨h',hh,_⟩
    exact Bool.noConfusion hh.1

theorem closed_path {S A : Type} (step : S→A→S→Prop) (states : List S)
    (closed : ∀ s∈states,∀ a t,step s a t→t∈states)
    {s t : S} {ws : List A} (hp : Path step s ws t) (hs : s∈states) :
    t∈states := by
  induction hp with
  | nil _=>exact hs
  | cons he hp ih=>exact ih (closed _ hs _ _ he)

#print axioms project_path
#print axioms lift_path
#print axioms exact_summary_paths
#print axioms representative_bisim
#print axioms right_inverse_not_enough
#print axioms closed_path
end A3142
