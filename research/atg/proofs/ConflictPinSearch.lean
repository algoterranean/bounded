import EncodingCount

namespace ATG.ConflictPinSearch
open ATG.EncodingCount

variable {A : Type} [DecidableEq A]

abbrev ReadPath (A : Type) := List (A×Bool)

/-- A genuine conflict in the supplied read record: both bit values
were read at the same position. -/
def conflict (p : ReadPath A) (x : A) : Prop :=
  (x,false)∈p ∧ (x,true)∈p

/-- The pin refinement keeps exactly paths consistent at every pinned
position. Unpinned forgotten rereads are not constrained by this test. -/
def accepted (p : ReadPath A) (pins : List A) : Prop :=
  ∀ x, x∈pins → ¬conflict p x

def coherent (p : ReadPath A) : Prop := ∀ x, ¬conflict p x

/-- The consistency test is exactly existence of a bit assignment
on the pinned positions matching every recorded occurrence there.
This is the read-level contract of R462's pin mechanism. -/
theorem pinned_assignment_iff (p : ReadPath A) (pins : List A) :
    accepted p pins ↔
      ∃ v : A→Bool, ∀ x b, x∈pins → (x,b)∈p → v x=b := by
  constructor
  · intro h
    let v : A→Bool := fun x => decide ((x,true)∈p)
    refine ⟨v,?_⟩
    intro x b hx hr
    cases b
    · have hn : (x,true)∉p := fun ht => h x hx ⟨hr,ht⟩
      simp [v,hn]
    · simp [v,hr]
  · rintro ⟨v,hv⟩ x hx ⟨h0,h1⟩
    have hfalse := hv x false hx h0
    have htrue := hv x true hx h1
    rw [hfalse] at htrue
    contradiction

theorem accepted_monotone (p : ReadPath A) (small large : List A)
    (sub : ∀ x, x∈small → x∈large) (h : accepted p large) :
    accepted p small :=
  fun x hx => h x (sub x hx)

theorem coherent_persists (p : ReadPath A) (h : coherent p) (pins : List A) :
    accepted p pins :=
  fun x _ => h x

/-- The candidate conflict list is computed from actual recorded
positions, not a guessed set of obstacles. Duplicate occurrences
may appear; they only repeat a branch. -/
def conflictPositions (p : ReadPath A) : List A :=
  (p.map Prod.fst).filter (fun x => decide ((x,false)∈p ∧ (x,true)∈p))

theorem conflictPositions_spec (p : ReadPath A) (x : A) :
    x∈conflictPositions p ↔ conflict p x := by
  unfold conflictPositions conflict
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨(x,false),h.1,rfl⟩,decide_eq_true h⟩

/-- All sampled actual conflicts at a query node, permitting
repeated path/position occurrences. -/
def pivots (samples : List (ReadPath A)) : List A :=
  samples.flatMap conflictPositions

theorem pivots_spec (samples : List (ReadPath A)) (x : A) :
    x∈pivots samples ↔ ∃ p, p∈samples ∧ conflict p x := by
  constructor
  · intro h
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp h
    exact ⟨p,hp,(conflictPositions_spec p x).mp hx⟩
  · rintro ⟨p,hp,hx⟩
    exact List.mem_flatMap.mpr ⟨p,hp,(conflictPositions_spec p x).mpr hx⟩

/-- Every conflict candidate at a node with retained sample paths is
outside the already pinned positions. Adding it is a strict new pin. -/
theorem pivots_fresh (samples : List (ReadPath A)) (pins : List A)
    (kept : ∀ p, p∈samples → accepted p pins)
    (x : A) (hx : x∈pivots samples) :
    x∉pins := by
  intro hin
  obtain ⟨p,hp,hc⟩ := (pivots_spec samples x).mp hx
  exact kept p hp x hin hc

/-- If a retained sample path disappears at an enlarged pinset,
one of its actual conflicts is newly pinned. The converse only
concerns the particular path, not every path with the same output. -/
theorem disappearing_path (p : ReadPath A) (pins target : List A)
    (kept : accepted p pins) (gone : ¬accepted p target) :
    ∃ x, x∈target ∧ x∉pins ∧ conflict p x := by
  by_cases h : ∃ x, x∈target ∧ x∉pins ∧ conflict p x
  · exact h
  · exfalso
    apply gone
    intro x hx hc
    by_cases hin : x∈pins
    · exact kept x hin hc
    · exact h ⟨x,hx,hin,hc⟩

theorem pin_conflict_eliminates (p : ReadPath A) (pins : List A)
    (x : A) (hx : conflict p x) : ¬accepted p (x::pins) :=
  fun h => h x (by simp) hx

/-- A finite bounded-depth branch tree enumerator. Each node itself
remains a candidate answer; each child adds one sampled conflict.
No decision procedure for the target rank property is built in. -/
def nodes (sample : List A→List (ReadPath A)) : Nat→List A→List (List A)
  | 0, pins => [pins]
  | depth+1, pins =>
      pins::(pivots (sample pins)).flatMap (fun x => nodes sample depth (x::pins))

/-- Each path record may have further replay, transition and output
data. Only its read projection participates in the conflict test;
different accepted paths with identical read lists are not identified. -/
def readSamples {P : Type} (sample : List A→List P)
    (reads : P→ReadPath A) (pins : List A) : List (ReadPath A) :=
  (sample pins).map reads

/-- The exact abstract rank-witness interface: at each bad node the
selected path records are retained there, and if all their output
vectors are in a later source hull, that hull cannot be small. Other
graph guards are preserved under a pin extension, as expressed by
the retained-output premise. -/
structure Oracle {P V : Type} (good : List A→Prop)
    (sample : List A→List P) (reads : P→ReadPath A)
    (output : P→V) (inHull : List A→V→Prop) where
  kept : ∀ pins, ¬good pins → ∀ p, p∈sample pins → accepted (reads p) pins
  retainedOutput : ∀ pins target p, ¬good pins → p∈sample pins →
    (∀ x, x∈pins→x∈target) → accepted (reads p) target → inHull target (output p)
  obstruction : ∀ pins, ¬good pins → ∀ target,
    (∀ p, p∈sample pins → inHull target (output p)) → ¬good target

/-- A successful target extension must contain a fresh pivot of an
actual retained sample path. This follows from the rank-obstruction
interface and exact read consistency, rather than an assumed pivot. -/
theorem target_has_pivot {P V : Type} {good : List A→Prop}
    {sample : List A→List P} {reads : P→ReadPath A}
    {output : P→V} {inHull : List A→V→Prop}
    (oracle : Oracle good sample reads output inHull)
    (pins target : List A) (sub : ∀ x, x∈pins→x∈target)
    (bad : ¬good pins) (success : good target) :
    ∃ x, x∈pivots (readSamples sample reads pins) ∧ x∈target ∧ x∉pins := by
  by_cases h : ∃ p, p∈sample pins ∧ ¬accepted (reads p) target
  · obtain ⟨p,hp,hgone⟩ := h
    obtain ⟨x,hx,hn,hc⟩ := disappearing_path (reads p) pins target
      (oracle.kept pins bad p hp) hgone
    exact ⟨x,(pivots_spec _ x).mpr
      ⟨reads p, List.mem_map.mpr ⟨p,hp,rfl⟩,hc⟩,hx,hn⟩
  · exfalso
    apply oracle.obstruction pins bad target _ success
    intro p hp
    apply oracle.retainedOutput pins target p bad hp sub
    by_cases ha : accepted (reads p) target
    · exact ha
    · exact False.elim (h ⟨p,hp,ha⟩)

/-- Complete for the *particular* finite pin representation:
if a small-hull target extends the current pins within the remaining
budget, some node of the actual conflict-branch tree is good and
is still a subset of that target. -/
theorem bounded_search_complete {P V : Type} {good : List A→Prop}
    {sample : List A→List P} {reads : P→ReadPath A}
    {output : P→V} {inHull : List A→V→Prop}
    (oracle : Oracle good sample reads output inHull)
    (depth : Nat) (pins target : List A)
    (nd : pins.Nodup) (sub : ∀ x, x∈pins → x∈target)
    (budget : target.length≤pins.length+depth)
    (success : good target) :
    ∃ answer, answer∈nodes (readSamples sample reads) depth pins ∧ good answer ∧
      answer.Nodup ∧ (∀ x, x∈answer→x∈target) ∧
      answer.length≤pins.length+depth := by
  induction depth generalizing pins with
  | zero =>
    by_cases hg : good pins
    · exact ⟨pins,by simp [nodes],hg,nd,sub,by omega⟩
    · obtain ⟨x,_,hxt,hn⟩ := target_has_pivot oracle pins target sub hg success
      have nd' := List.nodup_cons.mpr ⟨hn,nd⟩
      have sub' : ∀ a, a∈x::pins → a∈target := by
        intro a ha
        rcases List.mem_cons.mp ha with h|h
        · exact h.symm ▸ hxt
        · exact sub a h
      have hlen := length_le_subset (x::pins) target nd' sub'
      simp only [List.length_cons] at hlen
      omega
  | succ depth ih =>
    by_cases hg : good pins
    · exact ⟨pins,by simp [nodes],hg,nd,sub,by omega⟩
    · obtain ⟨x,hpivot,hxt,hn⟩ := target_has_pivot oracle pins target sub hg success
      have nd' := List.nodup_cons.mpr ⟨hn,nd⟩
      have sub' : ∀ a, a∈x::pins → a∈target := by
        intro a ha
        rcases List.mem_cons.mp ha with h|h
        · exact h.symm ▸ hxt
        · exact sub a h
      have hbudget : target.length≤(x::pins).length+depth := by
        simp only [List.length_cons]; omega
      obtain ⟨ans,hm,ha,hnd,hsub,hsize⟩ :=
        ih (x::pins) nd' sub' hbudget
      refine ⟨ans,?_,ha,hnd,hsub,?_⟩
      · rw [nodes]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,hpivot,hm⟩)
      · simp only [List.length_cons] at hsize
        omega

/-- Root search at empty pins: any target of size at most r can be
found by the depth-r conflict search. -/
theorem root_complete {P V : Type} {good : List A→Prop}
    {sample : List A→List P} {reads : P→ReadPath A}
    {output : P→V} {inHull : List A→V→Prop}
    (oracle : Oracle good sample reads output inHull)
    (r : Nat) (target : List A) (budget : target.length≤r)
    (success : good target) :
    ∃ answer, answer∈nodes (readSamples sample reads) r [] ∧ good answer ∧
      answer.Nodup ∧ answer.length≤r := by
  obtain ⟨ans,hm,hg,hn,_,hlen⟩ :=
    bounded_search_complete oracle r [] target (by simp)
      (by simp) (by simpa using budget) success
  exact ⟨ans,hm,hg,hn,by simpa using hlen⟩

/-- Deduplicate branch candidates against any fixed complete position
enumeration. No unbounded accumulated retired-set memory is needed. -/
def uniquePivots (positions : List A) (samples : List (ReadPath A)) : List A :=
  positions.filter (fun x => decide (x∈pivots samples))

theorem uniquePivots_spec (positions : List A) (samples : List (ReadPath A))
    (complete : ∀ x : A, x∈positions) (x : A) :
    x∈uniquePivots positions samples ↔ x∈pivots samples := by
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    exact List.mem_filter.mpr ⟨complete x,decide_eq_true h⟩

theorem uniquePivots_bound (positions : List A) (samples : List (ReadPath A))
    (nd : positions.Nodup) :
    (uniquePivots positions samples).Nodup ∧
      (uniquePivots positions samples).length≤positions.length :=
  ⟨nd.sublist List.filter_sublist, List.length_filter_le _ _⟩

def uniqueNodes (positions : List A) (sample : List A→List (ReadPath A)) :
    Nat→List A→List (List A)
  | 0, pins => [pins]
  | depth+1, pins =>
    pins::(uniquePivots positions (sample pins)).flatMap
      (fun x => uniqueNodes positions sample depth (x::pins))

/-- Removing duplicate branch occurrences preserves every node
reachable by the original conflict tree. -/
theorem uniqueNodes_cover (positions : List A) (sample : List A→List (ReadPath A))
    (complete : ∀ x : A, x∈positions) (depth : Nat) (pins answer : List A)
    (hm : answer∈nodes sample depth pins) :
    answer∈uniqueNodes positions sample depth pins := by
  induction depth generalizing pins with
  | zero => exact hm
  | succ depth ih =>
    rw [nodes,List.mem_cons] at hm
    rw [uniqueNodes,List.mem_cons]
    rcases hm with he|he
    · exact Or.inl he
    · obtain ⟨x,hpivot,hchild⟩ := List.mem_flatMap.mp he
      exact Or.inr (List.mem_flatMap.mpr
        ⟨x,(uniquePivots_spec positions _ complete x).mpr hpivot,ih _ hchild⟩)

/-- In a fixed finite-position positions the deduplicated search stays
complete, with at most one branch per conflict position at each node. -/
theorem finite_root_complete {P V : Type} {good : List A→Prop}
    {sample : List A→List P} {reads : P→ReadPath A}
    {output : P→V} {inHull : List A→V→Prop}
    (oracle : Oracle good sample reads output inHull)
    (positions : List A) (complete : ∀ x : A, x∈positions)
    (r : Nat) (target : List A) (budget : target.length≤r)
    (success : good target) :
    ∃ answer, answer∈uniqueNodes positions (readSamples sample reads) r [] ∧
      good answer ∧ answer.Nodup ∧ answer.length≤r := by
  obtain ⟨answer,hm,hg,hn,hsize⟩ := root_complete oracle r target budget success
  exact ⟨answer,uniqueNodes_cover positions _ complete r [] answer hm,hg,hn,hsize⟩

/-- Geometric node bound for an unpruned depth-limited tree with at
most B children per node. Duplicate candidate removal is essential
for charging B by the number of distinct physical positions. -/
def treeBound (B : Nat) : Nat→Nat
  | 0 => 1
  | depth+1 => 1+B*treeBound B depth

theorem flatMap_length_upper {X Y : Type} (xs : List X) (f : X→List Y)
    (B : Nat) (h : ∀ x, x∈xs → (f x).length≤B) :
    (xs.flatMap f).length≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem uniqueNodes_count (positions : List A) (sample : List A→List (ReadPath A))
    (nd : positions.Nodup) (depth : Nat) (pins : List A) :
    (uniqueNodes positions sample depth pins).length≤treeBound positions.length depth := by
  induction depth generalizing pins with
  | zero => simp [uniqueNodes,treeBound]
  | succ depth ih =>
    rw [uniqueNodes,List.length_cons,treeBound]
    have hb := (uniquePivots_bound positions (sample pins) nd).2
    have hflat := flatMap_length_upper (uniquePivots positions (sample pins))
      (fun x => uniqueNodes positions sample depth (x::pins))
      (treeBound positions.length depth) (fun x _ => ih (x::pins))
    have hcap := Nat.mul_le_mul_right (treeBound positions.length depth) hb
    omega

end ATG.ConflictPinSearch
#print axioms ATG.ConflictPinSearch.uniqueNodes_count
#print axioms ATG.ConflictPinSearch.finite_root_complete
#print axioms ATG.ConflictPinSearch.pinned_assignment_iff
#print axioms ATG.ConflictPinSearch.target_has_pivot
#print axioms ATG.ConflictPinSearch.root_complete
