import Std

namespace ATG.MomentSaturation

/-- Canonical squarefree subset coordinate (descending, no duplicates,
length at most r). -/
structure Index (M r : Nat) where
  vars : List (Fin M)
  sorted : vars.Pairwise (fun a b => b.val<a.val)
  bounded : vars.length≤r

theorem Index.nodup {M r : Nat} (S : Index M r) : S.vars.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply S.sorted.imp
  intro a b h he
  rw [he] at h
  omega

def eraseIndex {M r : Nat} (S : Index M r) (j : Fin M) : Index M r where
  vars := S.vars.erase j
  sorted := List.Pairwise.sublist List.erase_sublist S.sorted
  bounded := Nat.le_trans List.erase_sublist.length_le S.bounded

abbrev Bits (M : Nat) := Fin M→Bool
abbrev Moments (M r : Nat) := Index M r→Bool

def setBit {M : Nat} (v : Bits M) (j : Fin M) (b : Bool) : Bits M :=
  fun i => if i=j then b else v i

def feature {M r : Nat} (v : Bits M) : Moments M r :=
  fun S => S.vars.all v

def emptyIndex (M r : Nat) : Index M r where
  vars := []
  sorted := by simp
  bounded := by simp

def singletonIndex {M r : Nat} (j : Fin M) (hr : 1≤r) : Index M r where
  vars := [j]
  sorted := by simp
  bounded := by simpa using hr

theorem feature_constant {M r : Nat} (v : Bits M) :
    feature v (emptyIndex M r)=true := rfl

theorem feature_singleton {M r : Nat} (v : Bits M) (j : Fin M) (hr : 1≤r) :
    feature v (singletonIndex j hr)=v j := by simp [feature,singletonIndex]

/-- The degree-one coordinates retain the actual padded output,
while the empty monomial is a genuine constant feature. -/
theorem feature_injective {M r : Nat} (hr : 1≤r) (v w : Bits M)
    (h : feature (r:=r) v=feature w) : v=w := by
  funext j
  have hj := congrFun h (singletonIndex j hr)
  simpa [feature_singleton] using hj

/-- The explicit G455 linear set-index edge operator. -/
def momentSet {M r : Nat} (j : Fin M) (b : Bool) (x : Moments M r) : Moments M r :=
  fun S => if j∈S.vars then b && x (eraseIndex S j) else x S

theorem all_set_absent {M : Nat} (v : Bits M) (j : Fin M) (b : Bool)
    (xs : List (Fin M)) (h : j∉xs) :
    xs.all (setBit v j b)=xs.all v := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hne : a≠j := by intro he; exact h (by simp [he])
    have ht : j∉xs := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [List.all_cons,setBit,hne,ih ht]

/-- Exact squarefree monomial update when the written index occurs. -/
theorem all_set_present {M : Nat} (v : Bits M) (j : Fin M) (b : Bool)
    (xs : List (Fin M)) (nd : xs.Nodup) (h : j∈xs) :
    xs.all (setBit v j b)=(b && (xs.erase j).all v) := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with he|he
    · subst a
      simp [List.all_cons,setBit,List.erase_cons_head,all_set_absent v j b xs hna]
    · by_cases hne : a=j
      · subst a
        exact False.elim (hna he)
      · have hn : ¬(a==j)=true := by simpa using hne
        rw [List.all_cons,List.erase_cons_tail hn,List.all_cons,ih hnd he]
        simp only [setBit,hne,if_false]
        cases hv : v a <;> cases b <;> simp [hv]

/-- The lifted feature vector after a real bit write is exactly the
edge image, for every canonical squarefree coordinate. -/
theorem feature_set {M r : Nat} (v : Bits M) (j : Fin M) (b : Bool) :
    momentSet j b (feature (r:=r) v)=feature (setBit v j b) := by
  funext S
  unfold momentSet feature
  by_cases h : j∈S.vars
  · rw [if_pos h]
    exact (all_set_present v j b S.vars S.nodup h).symm
  · rw [if_neg h]
    exact (all_set_absent v j b S.vars h).symm

def zeroM {M r : Nat} : Moments M r := fun _ => false

def xorM {M r : Nat} (x y : Moments M r) : Moments M r :=
  fun S => x S ^^ y S

theorem momentSet_zero {M r : Nat} (j : Fin M) (b : Bool) :
    momentSet j b (zeroM (M:=M) (r:=r))=zeroM := by
  funext S
  unfold momentSet zeroM
  by_cases h : j∈S.vars <;> simp [h]

theorem momentSet_add {M r : Nat} (j : Fin M) (b : Bool) (x y : Moments M r) :
    momentSet j b (xorM x y)=xorM (momentSet j b x) (momentSet j b y) := by
  funext S
  unfold momentSet xorM
  by_cases h : j∈S.vars
  · simp only [h,if_true]
    cases b <;> simp
  · simp [h]

/-- Distinct actual written indices commute, so spatially reordered
append events agree on the genuine feature vectors. -/
theorem setBit_commute {M : Nat} (v : Bits M) (i j : Fin M) (a b : Bool)
    (hne : i≠j) :
    setBit (setBit v i a) j b=setBit (setBit v j b) i a := by
  funext k
  by_cases hi : k=i
  · subst k
    simp [setBit,hne,Ne.symm hne]
  · by_cases hj : k=j
    · subst k
      simp [setBit,hi,Ne.symm hne]
    · simp [setBit,hi,hj]

theorem feature_writes_commute {M r : Nat} (v : Bits M) (i j : Fin M)
    (a b : Bool) (hne : i≠j) :
    momentSet j b (momentSet i a (feature (r:=r) v)) =
      momentSet i a (momentSet j b (feature (r:=r) v)) := by
  rw [feature_set,feature_set,feature_set,feature_set,setBit_commute v i j a b hne]

/-- Explicit finite edge alphabet including stuttering nonappend edges. -/
inductive Label (M : Nat) where
  | id
  | write (j : Fin M) (b : Bool)

def applyBits {M : Nat} : Label M→Bits M→Bits M
  | .id, v => v
  | .write j b, v => setBit v j b

def applyMoments {M r : Nat} : Label M→Moments M r→Moments M r
  | .id, x => x
  | .write j b, x => momentSet j b x

theorem apply_feature {M r : Nat} (lab : Label M) (v : Bits M) :
    applyMoments lab (feature (r:=r) v)=feature (applyBits lab v) := by
  cases lab with
  | id => rfl
  | write j b => exact feature_set v j b

theorem apply_zero {M r : Nat} (lab : Label M) :
    applyMoments lab (zeroM (M:=M) (r:=r))=zeroM := by
  cases lab with
  | id => rfl
  | write j b => exact momentSet_zero j b

theorem apply_add {M r : Nat} (lab : Label M) (x y : Moments M r) :
    applyMoments lab (xorM x y)=xorM (applyMoments lab x) (applyMoments lab y) := by
  cases lab with
  | id => rfl
  | write j b => exact momentSet_add j b x y

/-- GF(2) span, inductively generated by zero, generators and XOR.
No extra scalar closure is needed over the Boolean field. -/
inductive Span {M r : Nat} (generators : Moments M r→Prop) : Moments M r→Prop
  | zero : Span generators zeroM
  | gen (x : Moments M r) : generators x→Span generators x
  | add (x y : Moments M r) : Span generators x→Span generators y→Span generators (xorM x y)

theorem span_mono {M r : Nat} {A B : Moments M r→Prop}
    (h : ∀ x, A x→Span B x) {x : Moments M r} (hx : Span A x) :
    Span B x := by
  induction hx with
  | zero => exact Span.zero
  | gen x hg => exact h x hg
  | add x y _ _ ihx ihy => exact Span.add x y ihx ihy

/-- A linear edge propagating every generator propagates its entire
span: the essential saturation closure invariant. -/
theorem span_edge {M r : Nat} {A B : Moments M r→Prop}
    (lab : Label M) (h : ∀ x, A x→Span B (applyMoments lab x))
    {x : Moments M r} (hx : Span A x) :
    Span B (applyMoments lab x) := by
  induction hx with
  | zero => rw [apply_zero]; exact Span.zero
  | gen x hg => exact h x hg
  | add x y _ _ ihx ihy =>
    rw [apply_add]
    exact Span.add _ _ ihx ihy

/-- Genuine finite paths in the supplied labelled graph. The path
payload is its actual output mask, updated only by traversed labels. -/
inductive Reach {M : Nat} {Node : Type}
    (edge : Node→Node→Label M→Prop) (start : Node) : Node→Bits M→Prop
  | initial : Reach edge start start (fun _ => false)
  | step {u w : Node} {v : Bits M} (lab : Label M) :
      Reach edge start u v → edge u w lab → Reach edge start w (applyBits lab v)

def actual {M r : Nat} {Node : Type}
    (edge : Node→Node→Label M→Prop) (start u : Node)
    (x : Moments M r) : Prop :=
  ∃ v, Reach edge start u v ∧ x=feature v

/-- Each supplied path-generator is a moment vector of a genuine path;
the finite saturated generator spans are closed under each genuine
edge. These are precisely the checked certificate conditions. -/
structure Saturated {M r : Nat} {Node : Type}
    (edge : Node→Node→Label M→Prop) (start : Node)
    (basis : Node→Moments M r→Prop) where
  initial : Span (basis start) (feature (fun _ => false))
  authentic : ∀ u x, basis u x→actual edge start u x
  closed : ∀ u w lab, edge u w lab →
    ∀ x, basis u x→Span (basis w) (applyMoments lab x)

/-- Every genuinely reachable output moment lies in the certified
saturated span. Induction is on actual path steps, not on guessed
output words or a deterministic subset construction. -/
theorem reachable_in_span {M r : Nat} {Node : Type}
    {edge : Node→Node→Label M→Prop} {start : Node}
    {basis : Node→Moments M r→Prop} (sat : Saturated edge start basis)
    {u : Node} {v : Bits M} (path : Reach edge start u v) :
    Span (basis u) (feature v) := by
  induction path with
  | initial => exact sat.initial
  | @step u w v lab _ hedge ih =>
    rw [← apply_feature]
    exact span_edge lab (sat.closed u w lab hedge) ih

/-- Saturated spaces are EXACT, not just upper approximations to all
allowed reachable feature vectors (the allowed graph itself may be a
conservative source). Both directions use the explicit provenance. -/
theorem saturation_exact {M r : Nat} {Node : Type}
    {edge : Node→Node→Label M→Prop} {start : Node}
    {basis : Node→Moments M r→Prop} (sat : Saturated edge start basis)
    (u : Node) (x : Moments M r) :
    Span (basis u) x ↔ Span (actual edge start u) x := by
  constructor
  · intro hx
    exact span_mono (fun a ha => Span.gen a (sat.authentic u a ha)) hx
  · intro hx
    apply span_mono _ hx
    intro a ha
    obtain ⟨v,hv,rfl⟩ := ha
    exact reachable_in_span sat hv

/-- An explicit polynomial linear functional on moment coordinates. -/
def functional {M r : Nat} (terms : List (Index M r)) (x : Moments M r) : Bool :=
  match terms with
  | [] => false
  | S::rest => x S ^^ functional rest x

theorem functional_zero {M r : Nat} (terms : List (Index M r)) :
    functional terms zeroM=false := by
  induction terms with
  | nil => rfl
  | cons S rest ih => simp [functional,zeroM,ih]

theorem xor_interchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem functional_add {M r : Nat} (terms : List (Index M r)) (x y : Moments M r) :
    functional terms (xorM x y)=(functional terms x ^^ functional terms y) := by
  induction terms with
  | nil => rfl
  | cons S rest ih =>
    simp only [functional,xorM,ih]
    exact xor_interchange _ _ _ _

/-- Any such functional zero on every basis representative is zero
throughout its span. -/
theorem span_test {M r : Nat} (terms : List (Index M r)) (basis : Moments M r→Prop)
    (zero : ∀ x, basis x→functional terms x=false)
    {x : Moments M r} (hx : Span basis x) : functional terms x=false := by
  induction hx with
  | zero => exact functional_zero terms
  | gen x h => exact zero x h
  | add x y _ _ ihx ihy => rw [functional_add,ihx,ihy]; rfl

/-- Relative-degree test coverage: a genuine source-output evaluator
agreeing with the degree-r polynomial on all reachable outputs must
vanish there if that polynomial vanishes on stored representatives. -/
theorem relative_test_coverage {M r : Nat} {Node : Type}
    {edge : Node→Node→Label M→Prop} {start : Node}
    {basis : Node→Moments M r→Prop} (sat : Saturated edge start basis)
    (u : Node) (terms : List (Index M r)) (f : Bits M→Bool)
    (agrees : ∀ v, Reach edge start u v → f v=functional terms (feature v))
    (zero : ∀ x, basis u x→functional terms x=false)
    (v : Bits M) (hv : Reach edge start u v) : f v=false := by
  rw [agrees v hv]
  exact span_test terms (basis u) zero (reachable_in_span sat hv)

/-- Testing the actual evaluator on authentic stored path outputs is
sufficient: authenticity and source agreement turn those checked zeros
into the moment-functional zeros needed for the span argument. -/
theorem representative_test_coverage {M r : Nat} {Node : Type}
    {edge : Node→Node→Label M→Prop} {start : Node}
    {basis : Node→Moments M r→Prop} (sat : Saturated edge start basis)
    (u : Node) (terms : List (Index M r)) (f : Bits M→Bool)
    (agrees : ∀ v, Reach edge start u v → f v=functional terms (feature v))
    (tested : ∀ v, Reach edge start u v → basis u (feature v) → f v=false)
    (v : Bits M) (hv : Reach edge start u v) : f v=false := by
  apply relative_test_coverage sat u terms f agrees _ v hv
  intro x hx
  obtain ⟨w,hw,rfl⟩ := sat.authentic u x hx
  rw [← agrees w hw]
  exact tested w hw hx

end ATG.MomentSaturation
#print axioms ATG.MomentSaturation.feature_injective
#print axioms ATG.MomentSaturation.representative_test_coverage
#print axioms ATG.MomentSaturation.feature_set
#print axioms ATG.MomentSaturation.feature_writes_commute
#print axioms ATG.MomentSaturation.saturation_exact
#print axioms ATG.MomentSaturation.relative_test_coverage
