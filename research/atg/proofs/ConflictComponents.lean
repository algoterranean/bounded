import Std

namespace ATG.ConflictComponents

/-- A forbidden support is a finite conjunction of row requirements.
A coherent assignment avoids it exactly when a listed requirement
is falsified. Empty forbidden supports cannot be avoided. -/
abbrev Support (Row Val : Type) := List (Row×Val)

def avoids {Row Val : Type} (w : Row→Val) (e : Support Row Val) : Prop :=
  ∃ r a, (r,a)∈e ∧ w r≠a

def satisfied {Row Val : Type} (w : Row→Val) (e : Support Row Val) : Prop :=
  ∀ r a, (r,a)∈e → w r=a

def compatible {Row Val : Type} (e f : Support Row Val) : Prop :=
  ∀ r a b, (r,a)∈e → (r,b)∈f → a=b

/-- A row is used in a component iff some actual forbidden support
in the component prescribes a value there. -/
def mentions {Row Val : Type} (events : List (Support Row Val)) (r : Row) : Prop :=
  ∃ e, e∈events ∧ ∃ a, (r,a)∈e

/-- Two cross-compatible components sharing a row necessarily use
one common prescribed alternative throughout both components.
This derives the shared-row rule directly from support compatibility. -/
theorem shared_row_common {Row Val : Type} (left right : List (Support Row Val))
    (cross : ∀ e, e∈left→∀ f, f∈right→compatible e f)
    (r : Row) (hl : mentions left r) (hr : mentions right r) :
    ∃ a, (∀ e, e∈left→∀ b, (r,b)∈e→b=a) ∧
      (∀ e, e∈right→∀ b, (r,b)∈e→b=a) := by
  obtain ⟨e,he,a,ha⟩ := hl
  obtain ⟨f,hf,b,hb⟩ := hr
  have h := cross e he f hf r a b ha hb
  exact ⟨a,fun x hx c hc => (cross x hx f hf r c b hc hb).trans h.symm,
    fun x hx c hc => (cross e he x hx r a c ha hc).symm⟩

/-- Overriding the shared row to a different admissible choice kills
all its requiring supports; a support not mentioning that row keeps
every previous falsifier. This is the explicit shared-row elimination
step used in component preprocessing. -/
def override {Row Val : Type} [DecidableEq Row]
    (w : Row→Val) (r : Row) (a : Val) : Row→Val :=
  fun x => if x=r then a else w x

theorem override_kills {Row Val : Type} [DecidableEq Row]
    (w : Row→Val) (e : Support Row Val) (r : Row) (a b : Val)
    (hr : (r,a)∈e) (h : b≠a) :
    avoids (override w r b) e :=
  ⟨r,a,hr,by simpa [override] using h⟩

theorem override_unmentioned {Row Val : Type} [DecidableEq Row]
    (w : Row→Val) (e : Support Row Val) (r : Row) (b : Val)
    (hn : ∀ a, (r,a)∉e) (old : avoids w e) :
    avoids (override w r b) e := by
  obtain ⟨x,a,hx,hne⟩ := old
  have hr : x≠r := fun he => hn a (he ▸ hx)
  exact ⟨x,a,hx,by simpa [override,hr] using hne⟩

/-- Every request carries a genuine local falsifier and its component,
rather than identifying two supports merely by some shared row. -/
structure Request (Comp Row Val : Type) where
  component : Comp
  row : Row
  required : Val

def requests {Comp Row Val : Type} [DecidableEq Val]
    (components : List Comp) (events : Comp→List (Support Row Val))
    (localChoice : Comp→Row→Val) : List (Request Comp Row Val) :=
  components.flatMap (fun c => (events c).flatMap (fun e =>
    (e.filter (fun p => decide (localChoice c p.1≠p.2))).map
      (fun p => ⟨c,p.1,p.2⟩)))

/-- The explicit request list is exactly the actual local support
requirements falsified by each supplied local solution. -/
theorem requests_spec {Comp Row Val : Type} [DecidableEq Val]
    (components : List Comp) (events : Comp→List (Support Row Val))
    (localChoice : Comp→Row→Val) (q : Request Comp Row Val) :
    q∈requests components events localChoice ↔
      q.component∈components ∧
      ∃ e, e∈events q.component ∧ (q.row,q.required)∈e ∧
        localChoice q.component q.row≠q.required := by
  constructor
  · intro h
    obtain ⟨c,hc,hq⟩ := List.mem_flatMap.mp h
    obtain ⟨e,he,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hm,hv⟩ := List.mem_filter.mp hp
    exact ⟨hc,e,he,hm,of_decide_eq_true hv⟩
  · rintro ⟨hc,e,he,hm,hv⟩
    exact List.mem_flatMap.mpr ⟨q.component,hc,
      List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr
        ⟨(q.row,q.required),List.mem_filter.mpr ⟨hm,decide_eq_true hv⟩,by cases q; rfl⟩⟩⟩

theorem find_some_mem {T : Type} (p : T→Bool) (xs : List T) (a : T)
    (h : xs.find? p=some a) : a∈xs := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    by_cases hb : p b=true
    · simp [List.find?,hb] at h
      exact List.mem_cons.mpr (Or.inl h.symm)
    · have hh : p b=false := by cases h : p b <;> simp_all
      simp only [List.find?,hh,Bool.false_eq_true,if_false] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Construct a single global assignment. For each row use the
first actual local falsifier request there, if any. Otherwise use
an arbitrary already admissible fallback value. -/
def merge {Comp Row Val : Type} [DecidableEq Row] [DecidableEq Val]
    (components : List Comp) (events : Comp→List (Support Row Val))
    (localChoice : Comp→Row→Val) (fallback : Row→Val) : Row→Val :=
  fun r =>
    match (requests components events localChoice).find? (fun q => decide (q.row=r)) with
    | none => fallback r
    | some q => localChoice q.component r

/-- Different graph components contain no contradictory support
requirements. Their internally different requirements are allowed. -/
def crossComponents {Comp Row Val : Type} (components : List Comp)
    (events : Comp→List (Support Row Val)) : Prop :=
  ∀ c, c∈components→∀ d, d∈components→c≠d→
    ∀ e, e∈events c→∀ f, f∈events d→compatible e f

/-- The merge preserves every individual genuine local falsifier,
even when its row is shared by many components. If another component
supplies the first request, cross-compatibility forces its prescribed
value to be precisely the same requirement we need to falsify. -/
theorem merge_preserves_falsifier {Comp Row Val : Type}
    [DecidableEq Row] [DecidableEq Val]
    (components : List Comp) (events : Comp→List (Support Row Val))
    (cross : crossComponents components events)
    (localChoice : Comp→Row→Val) (fallback : Row→Val)
    (c : Comp) (hc : c∈components) (e : Support Row Val) (he : e∈events c)
    (r : Row) (a : Val) (hr : (r,a)∈e) (hlocal : localChoice c r≠a) :
    merge components events localChoice fallback r≠a := by
  have hex : (⟨c,r,a⟩ : Request Comp Row Val)∈requests components events localChoice :=
    (requests_spec _ _ _ _).mpr ⟨hc,e,he,hr,hlocal⟩
  unfold merge
  cases h : (requests components events localChoice).find? (fun q => decide (q.row=r)) with
  | none =>
    have hfalse := (List.find?_eq_none.mp h) _ hex
    exact False.elim (hfalse (by simp))
  | some q =>
    have hq := find_some_mem _ _ q h
    have htrue := List.find?_some h
    have hrq : q.row=r := of_decide_eq_true htrue
    obtain ⟨hcomp,f,hf,hrequire,hvalue⟩ := (requests_spec _ _ _ _).mp hq
    rw [hrq] at hrequire hvalue
    change localChoice q.component r≠a
    by_cases hsame : q.component=c
    · rw [hsame]
      exact hlocal
    · have heq : a=q.required :=
        cross c hc q.component hcomp (Ne.symm hsame)
          e he f hf r a q.required hr hrequire
      rw [heq]
      exact hvalue

/-- Local assignments and fallback must be admissible at each actual
row. Since the merge picks one of those values, it preserves the
domain restriction without extending the domain or inventing values. -/
theorem merge_admissible {Comp Row Val : Type} [DecidableEq Row] [DecidableEq Val]
    (components : List Comp) (events : Comp→List (Support Row Val))
    (localChoice : Comp→Row→Val) (fallback : Row→Val)
    (allowed : Row→Val→Prop)
    (hlocal : ∀ c, c∈components→∀ r, allowed r (localChoice c r))
    (hfallback : ∀ r, allowed r (fallback r)) :
    ∀ r, allowed r (merge components events localChoice fallback r) := by
  intro r
  unfold merge
  cases h : (requests components events localChoice).find? (fun q => decide (q.row=r)) with
  | none => exact hfallback r
  | some q =>
    have hq := find_some_mem _ _ q h
    have hc := ((requests_spec _ _ _ _).mp hq).1
    exact hlocal q.component hc r

/-- Every supplied local solution avoids its own component's support
events. Their combined assignment avoids all components at once,
even if some rows are shared and even if singleton domains occur. -/
theorem merge_avoids_all {Comp Row Val : Type} [DecidableEq Row] [DecidableEq Val]
    (components : List Comp) (events : Comp→List (Support Row Val))
    (cross : crossComponents components events)
    (localChoice : Comp→Row→Val) (fallback : Row→Val)
    (localSat : ∀ c, c∈components→∀ e, e∈events c→avoids (localChoice c) e) :
    ∀ c, c∈components→∀ e, e∈events c→
      avoids (merge components events localChoice fallback) e := by
  intro c hc e he
  obtain ⟨r,a,hr,ha⟩ := localSat c hc e he
  exact ⟨r,a,hr,merge_preserves_falsifier components events cross
    localChoice fallback c hc e he r a hr ha⟩

/-- Exact component satisfiability equivalence at the finite support
level. The reverse direction gives one concrete merged assignment,
not merely separate local models. The supplied fallback represents
nonempty actual row domains (needed also for an empty component list). -/
theorem component_sat_iff {Comp Row Val : Type} [DecidableEq Row] [DecidableEq Val]
    (components : List Comp) (events : Comp→List (Support Row Val))
    (cross : crossComponents components events) (allowed : Row→Val→Prop)
    (fallback : Row→Val) (hfallback : ∀ r, allowed r (fallback r)) :
    (∃ w : Row→Val, (∀ r, allowed r (w r)) ∧
       ∀ c, c∈components→∀ e, e∈events c→avoids w e) ↔
    (∀ c, c∈components→∃ w : Row→Val, (∀ r, allowed r (w r)) ∧
       ∀ e, e∈events c→avoids w e) := by
  constructor
  · rintro ⟨w,ha,hs⟩ c hc
    exact ⟨w,ha,hs c hc⟩
  · intro h
    classical
    let localChoice : Comp→Row→Val := fun c =>
      if hc : c∈components then Classical.choose (h c hc) else fallback
    have hall : ∀ c, c∈components→∀ r, allowed r (localChoice c r) := by
      intro c hc r
      simp only [localChoice,dif_pos hc]
      exact (Classical.choose_spec (h c hc)).1 r
    have hsat : ∀ c, c∈components→∀ e, e∈events c→avoids (localChoice c) e := by
      intro c hc e he
      simp only [localChoice,dif_pos hc]
      exact (Classical.choose_spec (h c hc)).2 e he
    exact ⟨merge components events localChoice fallback,
      merge_admissible components events localChoice fallback allowed hall hfallback,
      merge_avoids_all components events cross localChoice fallback hsat⟩

/-- The actual ground-stage interpretation is only concluded through
an independently verified completeness implication for its support
encoding. The component theorem cannot establish that premise. -/
theorem component_stage_valid {Comp Row Val : Type}
    [DecidableEq Row] [DecidableEq Val]
    (components : List Comp) (events : Comp→List (Support Row Val))
    (cross : crossComponents components events) (allowed : Row→Val→Prop)
    (fallback : Row→Val) (hfallback : ∀ r, allowed r (fallback r))
    (valid : (Row→Val)→Prop)
    (complete : ∀ w, (∀ r, allowed r (w r)) →
      (∀ c, c∈components→∀ e, e∈events c→avoids w e)→valid w)
    (localSat : ∀ c, c∈components→∃ w : Row→Val, (∀ r, allowed r (w r)) ∧
      ∀ e, e∈events c→avoids w e) :
    ∃ w, valid w := by
  obtain ⟨w,ha,hs⟩ := (component_sat_iff components events cross allowed fallback hfallback).mpr localSat
  exact ⟨w,complete w ha hs⟩

/-- Fixing a row either kills an event (None) if the required value
disagrees, or removes exactly those satisfied row requirements from
the event (Some residual). An empty surviving residual is not killed:
it is a forbidden event with no remaining falsifier. -/
def restrictEvent {Row Val : Type} [DecidableEq Row] [DecidableEq Val]
    (r : Row) (a : Val) (e : Support Row Val) : Option (Support Row Val) :=
  if e.any (fun p => decide (p.1=r ∧ p.2≠a)) then none
  else some (e.filter (fun p => decide (p.1≠r)))

theorem restrictEvent_spec {Row Val : Type} [DecidableEq Row] [DecidableEq Val]
    (r : Row) (a : Val) (e : Support Row Val) (w : Row→Val) :
    avoids (override w r a) e ↔
      match restrictEvent r a e with
      | none => True
      | some residual => avoids w residual := by
  unfold restrictEvent
  by_cases h : e.any (fun p => decide (p.1=r ∧ p.2≠a))=true
  · rw [if_pos h]
    obtain ⟨p,hp,hd⟩ := List.any_eq_true.mp h
    obtain ⟨hr,hne⟩ := of_decide_eq_true hd
    obtain ⟨x,b⟩ := p
    change x=r at hr
    change b≠a at hne
    subst x
    exact ⟨fun _ => trivial,fun _ => override_kills w e r b a hp (Ne.symm hne)⟩
  · rw [if_neg h]
    constructor
    · rintro ⟨x,b,hb,hne⟩
      have hx : x≠r := by
        intro he
        subst x
        have hab : a≠b := by simpa [override] using hne
        have htrue : e.any (fun p => decide (p.1=r ∧ p.2≠a))=true :=
          List.any_eq_true.mpr ⟨(r,b),hb,decide_eq_true ⟨rfl,Ne.symm hab⟩⟩
        exact h htrue
      exact ⟨x,b,List.mem_filter.mpr ⟨hb,decide_eq_true hx⟩,by
        simpa [override,hx] using hne⟩
    · rintro ⟨x,b,hb,hne⟩
      obtain ⟨hm,hx⟩ := List.mem_filter.mp hb
      have hr : x≠r := of_decide_eq_true hx
      exact ⟨x,b,hm,by simpa [override,hr] using hne⟩

def restrictFamily {Row Val : Type} [DecidableEq Row] [DecidableEq Val]
    (r : Row) (a : Val) (events : List (Support Row Val)) : List (Support Row Val) :=
  events.filterMap (restrictEvent r a)

/-- Exact residual family equivalence after fixing a row, including
singleton rows and empty residual supports. -/
theorem restrictFamily_spec {Row Val : Type} [DecidableEq Row] [DecidableEq Val]
    (r : Row) (a : Val) (events : List (Support Row Val)) (w : Row→Val) :
    (∀ e, e∈events→avoids (override w r a) e) ↔
      (∀ e, e∈restrictFamily r a events→avoids w e) := by
  constructor
  · intro h e he
    obtain ⟨old,hold,heq⟩ := List.mem_filterMap.mp he
    have hs := (restrictEvent_spec r a old w).mp (h old hold)
    rw [heq] at hs
    exact hs
  · intro h e he
    apply (restrictEvent_spec r a e w).mpr
    cases heq : restrictEvent r a e with
    | none => trivial
    | some residual =>
      exact h residual (List.mem_filterMap.mpr ⟨e,he,heq⟩)

end ATG.ConflictComponents
#print axioms ATG.ConflictComponents.restrictFamily_spec
#print axioms ATG.ConflictComponents.shared_row_common
#print axioms ATG.ConflictComponents.merge_preserves_falsifier
#print axioms ATG.ConflictComponents.component_sat_iff
#print axioms ATG.ConflictComponents.component_stage_valid
