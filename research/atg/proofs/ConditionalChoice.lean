import Std

namespace ATG.ConditionalChoice

variable {A : Type} [DecidableEq A]

/-- A finite choice world consists of exactly one value from each
supplied row. Rows may have different numbers of alternatives. -/
def worlds : List (List A)→List (List A)
  | [] => [[]]
  | row::rest => row.flatMap (fun a => (worlds rest).map (fun t => a::t))

def worldCount : List (List A)→Nat
  | [] => 1
  | row::rest => row.length*worldCount rest

def sumOver {T : Type} (xs : List T) (f : T→Nat) : Nat := (xs.map f).sum

theorem sum_constant {T : Type} (xs : List T) (f : T→Nat) (c : Nat)
    (h : ∀ x, x∈xs→f x=c) :
    sumOver xs f=xs.length*c := by
  induction xs with
  | nil => simp [sumOver]
  | cons a xs ih =>
    simp only [sumOver,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    rw [h a (by simp),ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    omega

theorem worlds_length (rows : List (List A)) :
    (worlds rows).length=worldCount rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [worlds,List.length_flatMap,worldCount]
    change sumOver row (fun a => ((worlds rest).map (fun t => a::t)).length)=_
    apply sum_constant
    intro a ha
    rw [List.length_map,ih]

/-- A coherent partial assignment has one optional required value
per row. Repeated conflicting same-row requirements must be rejected
when extracting this list from an actual support. -/
def allowed (p : Option A) (a : A) : Bool :=
  match p with
  | none => true
  | some b => decide (a=b)

def eventMatches : List (Option A)→List A→Bool
  | [], [] => true
  | p::ps,a::as => allowed p a && eventMatches ps as
  | _, _ => false

def restricted : List (List A)→List (Option A)→List (List A)
  | row::rest,p::ps => row.filter (allowed p)::restricted rest ps
  | _, _ => []

/-- Condition an event on its first chosen value, exactly rather
than using an unverified independence assumption. -/
theorem branch_filter (p : Option A) (ps : List (Option A)) (a : A)
    (tails : List (List A)) :
    ((tails.map (fun t => a::t)).filter (eventMatches (p::ps))) =
      if allowed p a then (tails.filter (eventMatches ps)).map (fun t => a::t) else [] := by
  rw [List.filter_map]
  by_cases h : allowed p a=true
  · simp only [h,if_true]
    congr 1
    apply List.filter_congr
    intro t _
    simp [Function.comp_def,eventMatches,h]
  · have hf : allowed p a=false := by cases he : allowed p a <;> simp_all
    simp only [hf,Bool.false_eq_true,if_false]
    have hz : tails.filter ((eventMatches (p::ps)) ∘ (fun t => a::t))=[] := by
      induction tails with
      | nil => rfl
      | cons t tails ih => simp [List.filter,Function.comp_def,eventMatches,hf,ih]
    rw [hz]
    rfl

theorem flatMap_conditioned {X Y : Type} (xs : List X) (p : X→Bool) (f : X→List Y) :
    xs.flatMap (fun x => if p x then f x else [])=(xs.filter p).flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [List.flatMap_cons,List.filter,h,ih]

/-- Exact event enumeration: filtering the Cartesian choice worlds
by one coherent partial assignment equals independently restricting
each specified row. No probability axiom is assumed. -/
theorem filter_worlds (rows : List (List A)) (pat : List (Option A))
    (hlen : rows.length=pat.length) :
    (worlds rows).filter (eventMatches pat)=worlds (restricted rows pat) := by
  induction rows generalizing pat with
  | nil =>
    have hp : pat=[] := by simpa using hlen.symm
    simp [hp,worlds,eventMatches,restricted]
  | cons row rest ih =>
    cases pat with
    | nil => simp at hlen
    | cons p ps =>
      have hlen' : rest.length=ps.length := by simpa using hlen
      rw [worlds,List.filter_flatMap,restricted,worlds]
      have hfun :
          (fun a => ((worlds rest).map (fun t => a::t)).filter (eventMatches (p::ps))) =
          (fun a => if allowed p a then (worlds (restricted rest ps)).map (fun t => a::t) else []) := by
        funext a
        rw [branch_filter,ih ps hlen']
      rw [hfun,flatMap_conditioned]

/-- Exact unnormalised probability numerator of an event on uniform
independent row choices. The denominator is worldCount rows. -/
def eventCount (rows : List (List A)) (pat : List (Option A)) : Nat :=
  (worlds rows).filter (eventMatches pat) |>.length

theorem eventCount_exact (rows : List (List A)) (pat : List (Option A))
    (hlen : rows.length=pat.length) :
    eventCount rows pat=worldCount (restricted rows pat) := by
  unfold eventCount
  rw [filter_worlds rows pat hlen,worlds_length]

/-- Distinct alternatives imply that a fixed admissible row choice
has exactly one retained occurrence. This is where uniform independent
event probability 1/row.length comes from. -/
theorem fixed_choice_length (row : List A) (a : A) (nd : row.Nodup) (ha : a∈row) :
    (row.filter (allowed (some a))).length=1 := by
  induction row with
  | nil => simp at ha
  | cons x row ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp nd
    by_cases he : x=a
    · subst x
      have hn' : row.filter (allowed (some a))=[] := by
        by_cases h : row.filter (allowed (some a))=[]
        · exact h
        · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
          have hh := List.mem_filter.mp hx
          have he : x=a := of_decide_eq_true hh.2
          exact False.elim (hn (he ▸ hh.1))
      simp [List.filter,allowed,hn']
    · have ht : a∈row := (List.mem_cons.mp ha).resolve_left (Ne.symm he)
      simp [List.filter,allowed,he,ih hnd ht]

/-- Total weighted cost over the finite choice worlds. The cost may
count all actual forbidden support events, not only distinct bad
worlds. -/
def totalCost (rows : List (List A)) (cost : List A→Nat) : Nat :=
  sumOver (worlds rows) cost

theorem sum_append {T : Type} (xs ys : List T) (f : T→Nat) :
    sumOver (xs++ys) f=sumOver xs f+sumOver ys f := by
  induction xs with
  | nil => simp [sumOver]
  | cons a xs ih => simp only [sumOver,List.cons_append,List.map_cons,List.sum_cons] at *; omega

theorem sum_map {A B : Type} (xs : List A) (f : A→B) (g : B→Nat) :
    sumOver (xs.map f) g=sumOver xs (fun x => g (f x)) := by
  simp [sumOver,List.map_map,Function.comp_def]

theorem sum_flatMap {X Y : Type} (xs : List X) (f : X→List Y) (g : Y→Nat) :
    sumOver (xs.flatMap f) g=sumOver xs (fun x => sumOver (f x) g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,sum_append,ih]
    rfl

/-- Partition total integer cost according to the first actual row
choice. This is the exact conditional-expectation averaging identity. -/
theorem first_choice_total (row : List A) (rest : List (List A))
    (cost : List A→Nat) :
    totalCost (row::rest) cost =
      sumOver row (fun a => totalCost rest (fun z => cost (a::z))) := by
  unfold totalCost
  rw [worlds,sum_flatMap]
  congr 1
  funext a
  exact sum_map _ _ _

theorem sum_lower {T : Type} (xs : List T) (f : T→Nat) (c : Nat)
    (h : ∀ a, a∈xs→c≤f a) :
    xs.length*c≤sumOver xs f := by
  induction xs with
  | nil => simp [sumOver]
  | cons a xs ih =>
    have ha := h a (by simp)
    have htail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [sumOver,List.length_cons,Nat.add_mul,Nat.one_mul,List.map_cons,List.sum_cons] at *
    omega

/-- Strict average below an integer threshold forces an actual row
choice below the same threshold. -/
theorem below_average {T : Type} (xs : List T) (f : T→Nat) (c : Nat)
    (h : sumOver xs f<xs.length*c) :
    ∃ a, a∈xs∧f a<c := by
  by_cases he : ∃ a, a∈xs∧f a<c
  · exact he
  · exfalso
    have hl : ∀ a, a∈xs→c≤f a := by
      intro a ha
      by_cases hlt : f a<c
      · exact False.elim (he ⟨a,ha,hlt⟩)
      · omega
    have hge := sum_lower xs f c hl
    omega

/-- Constructive-in-structure conditional choice: if total cost is
strictly below the number of worlds, one may fix an actual first row
while preserving that invariant, then recurse to a zero-cost world.
There is no assumed independence of the bad events themselves. -/
theorem greedy_zero_world (rows : List (List A)) (cost : List A→Nat)
    (small : totalCost rows cost<worldCount rows) :
    ∃ w, w∈worlds rows ∧ cost w=0 := by
  induction rows generalizing cost with
  | nil =>
    have hz : cost []=0 := by
      change cost []+0<1 at small
      omega
    exact ⟨[],by simp [worlds],hz⟩
  | cons row rest ih =>
    rw [first_choice_total,worldCount] at small
    obtain ⟨a,ha,hsmall⟩ := below_average row
      (fun a => totalCost rest (fun z => cost (a::z))) (worldCount rest) small
    obtain ⟨w,hw,hzero⟩ := ih (fun z => cost (a::z)) hsmall
    exact ⟨a::w,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨w,hw,rfl⟩⟩,hzero⟩

/-- Finite exchange of the cost/event sums. -/
theorem sum_add {T : Type} (xs : List T) (f g : T→Nat) :
    sumOver xs (fun x => f x+g x)=sumOver xs f+sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumOver,List.map_cons,List.sum_cons] at *
    omega

theorem sum_zero {T : Type} (xs : List T) : sumOver xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [sumOver] at *; omega

theorem sums_commute {X Y : Type} (xs : List X) (ys : List Y) (f : X→Y→Nat) :
    sumOver xs (fun x => sumOver ys (f x))=
      sumOver ys (fun y => sumOver xs (fun x => f x y)) := by
  induction xs with
  | nil => change 0= sumOver ys (fun _ => 0); exact (sum_zero ys).symm
  | cons a xs ih =>
    change sumOver ys (f a)+sumOver xs (fun x => sumOver ys (f x))=
      sumOver ys (fun y => f a y+sumOver xs (fun x => f x y))
    rw [sum_add,ih]

theorem filter_count_sum {T : Type} (xs : List T) (p : T→Bool) :
    (xs.filter p).length=sumOver xs (fun x => if p x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [List.filter,h,sumOver] at * <;> omega

/-- Number of actually violated support events in a world. -/
def violations (events : List (List (Option A))) (w : List A) : Nat :=
  (events.filter (fun p => eventMatches p w)).length

/-- Summing violations over worlds equals summing each event's exact
count. This allows a sound integer union bound even for overlapping
or strongly dependent conflict supports. -/
theorem total_violations (rows : List (List A)) (events : List (List (Option A))) :
    totalCost rows (violations events)=sumOver events (eventCount rows) := by
  unfold totalCost
  calc
    _ = sumOver (worlds rows) (fun w => sumOver events (fun p => if eventMatches p w then 1 else 0)) := by
      congr 1
      funext w
      exact filter_count_sum events _
    _ = sumOver events (fun p => sumOver (worlds rows) (fun w => if eventMatches p w then 1 else 0)) :=
      sums_commute _ _ _
    _ = _ := by
      congr 1
      funext p
      exact (filter_count_sum (worlds rows) (eventMatches p)).symm

/-- If the sum of exact event counts is less than the Cartesian world
count, repeatedly fix a good first choice. The output avoids every
actual forbidden support, irrespective of overlap among events. -/
theorem support_union_bound (rows : List (List A)) (events : List (List (Option A)))
    (bound : sumOver events (eventCount rows)<worldCount rows) :
    ∃ w, w∈worlds rows ∧ ∀ p, p∈events→eventMatches p w=false := by
  rw [← total_violations] at bound
  obtain ⟨w,hw,hzero⟩ := greedy_zero_world rows (violations events) bound
  refine ⟨w,hw,?_⟩
  intro p hp
  cases h : eventMatches p w
  · rfl
  · have hm : p∈events.filter (fun q => eventMatches q w) :=
      List.mem_filter.mpr ⟨hp,h⟩
    have hlen := List.length_pos_iff.mpr (List.ne_nil_of_mem hm)
    exact False.elim (by unfold violations at hzero; omega)

/-- Link to the actual stage only under the checked complete support
condition. Avoiding the enumerated events implies the genuine
admissibility property exactly when that source implication holds. -/
theorem conditional_stage_choice (rows : List (List A))
    (events : List (List (Option A))) (valid : List A→Prop)
    (bound : sumOver events (eventCount rows)<worldCount rows)
    (complete : ∀ w, w∈worlds rows →
      (∀ p, p∈events→eventMatches p w=false)→valid w) :
    ∃ w, w∈worlds rows ∧ valid w := by
  obtain ⟨w,hw,hs⟩ := support_union_bound rows events bound
  exact ⟨w,hw,complete w hw hs⟩

/-- Compatibility means prescribed alternatives agree whenever both
supports fix the same row. Supports with disjoint rows are included. -/
def cellCompatible (p q : Option A) : Prop :=
  ∀ a b, p=some a→q=some b→a=b

def compatible : List (Option A)→List (Option A)→Prop
  | [], [] => True
  | p::ps,q::qs => cellCompatible p q ∧ compatible ps qs
  | _,_ => False

/-- Uniform-world forcing: replace prescribed rows by their actual
required values, leaving all other choices unchanged. -/
def force : List (Option A)→List A→List A
  | [], w => w
  | _, [] => []
  | none::ps,a::as => a::force ps as
  | some b::ps,_::as => b::force ps as

theorem cell_force_allowed (p q : Option A) (a : A)
    (hc : cellCompatible p q) (ha : allowed q a=true) :
    allowed q (p.getD a)=true := by
  cases p with
  | none => exact ha
  | some b =>
    cases q with
    | none => rfl
    | some c =>
      have he := hc b c rfl rfl
      simp [allowed,he]

/-- For compatible supports, forcing the first event can never
destroy a satisfied second event. This is the finite coupling
direction used by the lopsided dependency argument. -/
theorem compatible_force_preserves (p q : List (Option A)) (w : List A)
    (hc : compatible p q) (hq : eventMatches q w=true) :
    eventMatches q (force p w)=true := by
  induction p generalizing q w with
  | nil =>
    cases q with
    | nil => exact hq
    | cons q qs => contradiction
  | cons p ps ih =>
    cases q with
    | nil => contradiction
    | cons q qs =>
      cases w with
      | nil => simp [eventMatches] at hq
      | cons a rest =>
        obtain ⟨hcell,htail⟩ := hc
        obtain ⟨ha,hr⟩ := Bool.and_eq_true_iff.mp hq
        have hf := cell_force_allowed p q a hcell ha
        have ht := ih qs rest htail hr
        cases p <;> simpa [force,eventMatches,Option.getD,hf,ht]

/-- The event that all compatible supports are avoided cannot be
created by forcing p: avoidance after forcing implies avoidance
before forcing. It is not asserted that incompatible events satisfy
this direction. -/
theorem compatible_avoidance_monotone (p : List (Option A))
    (events : List (List (Option A))) (w : List A)
    (hc : ∀ q, q∈events→compatible p q)
    (after : ∀ q, q∈events→eventMatches q (force p w)=false) :
    ∀ q, q∈events→eventMatches q w=false := by
  intro q hq
  cases h : eventMatches q w
  · rfl
  · have hp := compatible_force_preserves p q w (hc q hq) h
    rw [after q hq] at hp
    contradiction

/-- Each row has distinct actual choices; every prescribed value
is present in its row. Length alignment is part of this recursive
certificate. -/
def admissible : List (List A)→List (Option A)→Prop
  | [], [] => True
  | row::rest,p::ps =>
    row.Nodup ∧ (match p with | none => True | some a => a∈row) ∧
      admissible rest ps
  | _,_ => False

def fixedFactor : List (List A)→List (Option A)→Nat
  | [], _ => 1
  | row::rest,none::ps => fixedFactor rest ps
  | row::rest,some _::ps => row.length*fixedFactor rest ps
  | _,_ => 1

theorem fixed_choice_single (row : List A) (a : A) (nd : row.Nodup) (ha : a∈row) :
    row.filter (allowed (some a))=[a] := by
  have hl := fixed_choice_length row a nd ha
  have hm : a∈row.filter (allowed (some a)) := List.mem_filter.mpr ⟨ha,by simp [allowed]⟩
  cases h : row.filter (allowed (some a)) with
  | nil => simp [h] at hm
  | cons b tail =>
    have ht : tail=[] := List.length_eq_zero_iff.mp (by rw [h] at hl; simpa using hl)
    rw [h,ht] at hm
    have he : a=b := by simpa using hm
    simp [he,ht]

theorem sum_scale {T : Type} (xs : List T) (f : T→Nat) (k : Nat) :
    sumOver xs (fun x => k*f x)=k*sumOver xs f := by
  induction xs with
  | nil => simp [sumOver]
  | cons a xs ih =>
    simp only [sumOver,List.map_cons,List.sum_cons] at *
    rw [ih,Nat.mul_add]

theorem sum_agree {T : Type} (xs : List T) (f g : T→Nat)
    (h : ∀ a, a∈xs→f a=g a) : sumOver xs f=sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumOver,List.map_cons,List.sum_cons] at *
    rw [h a (by simp),ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

/-- Exact uniform forcing pushforward: each conditioned world has
the same number of original preimages, the product of full row sizes
at prescribed coordinates. This is proved on integer costs. -/
theorem force_total (rows : List (List A)) (pat : List (Option A))
    (ad : admissible rows pat) (cost : List A→Nat) :
    totalCost rows (fun w => cost (force pat w)) =
      fixedFactor rows pat * totalCost (restricted rows pat) cost := by
  induction rows generalizing pat cost with
  | nil =>
    cases pat with
    | nil => simp [totalCost,worlds,sumOver,force,fixedFactor,restricted]
    | cons p ps => contradiction
  | cons row rest ih =>
    cases pat with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨hnd,hmem,had⟩ := ad
      cases p with
      | none =>
        rw [first_choice_total,restricted,fixedFactor]
        have hr : row.filter (allowed none)=row := by simp [allowed]
        rw [hr,first_choice_total]
        have h := sum_agree row
          (fun a => totalCost rest (fun z => cost (force (none::ps) (a::z))))
          (fun a => fixedFactor rest ps*totalCost (restricted rest ps) (fun z => cost (a::z)))
          (fun a _ => ih ps had (fun z => cost (a::z)))
        rw [h,sum_scale]
      | some b =>
        rw [first_choice_total,restricted,fixed_choice_single row b hnd hmem,
          fixedFactor,first_choice_total]
        have h := sum_constant row
          (fun a => totalCost rest (fun z => cost (force (some b::ps) (a::z))))
          (fixedFactor rest ps*totalCost (restricted rest ps) (fun z => cost (b::z)))
          (fun a _ => ih ps had (fun z => cost (b::z)))
        rw [h]
        simp [sumOver,Nat.mul_assoc]

theorem total_one (rows : List (List A)) :
    totalCost rows (fun _ => 1)=worldCount rows := by
  unfold totalCost
  rw [sum_constant _ _ 1 (by simp),Nat.mul_one,worlds_length]

theorem force_worlds_count (rows : List (List A)) (pat : List (Option A))
    (ad : admissible rows pat) :
    worldCount rows=fixedFactor rows pat*worldCount (restricted rows pat) := by
  have h := force_total rows pat ad (fun _ => 1)
  simpa only [total_one] using h

theorem sum_mono {T : Type} (xs : List T) (f g : T→Nat)
    (h : ∀ a, a∈xs→f a≤g a) :
    sumOver xs f≤sumOver xs g := by
  induction xs with
  | nil => simp [sumOver]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [sumOver,List.map_cons,List.sum_cons] at *
    omega

def avoidCost (events : List (List (Option A))) (w : List A) : Nat :=
  if events.any (fun q => eventMatches q w) then 0 else 1

theorem compatible_avoidCost (p : List (Option A)) (events : List (List (Option A)))
    (hc : ∀ q, q∈events→compatible p q) (w : List A) :
    avoidCost events (force p w)≤avoidCost events w := by
  unfold avoidCost
  by_cases h : events.any (fun q => eventMatches q w)=true
  · obtain ⟨q,hq,ht⟩ := List.any_eq_true.mp h
    have hf := compatible_force_preserves p q w (hc q hq) ht
    have he : events.any (fun q => eventMatches q (force p w))=true :=
      List.any_eq_true.mpr ⟨q,hq,hf⟩
    simp [h,he]
  · have hf : events.any (fun q => eventMatches q w)=false := by
      cases he : events.any (fun q => eventMatches q w) <;> simp_all
    cases he : events.any (fun q => eventMatches q (force p w)) <;> simp [hf,he]

/-- Exact lopsided conditioning inequality in cross-multiplied
integer form. With positive denominators it says that conditioning
on a coherent support cannot increase the probability of avoiding
a family of compatible supports. The same inequality, by Bayes,
bounds the probability of p conditional on their avoidance by the
unconditional probability of p. No LLL conclusion is assumed. -/
theorem compatible_conditioning (rows : List (List A)) (p : List (Option A))
    (ad : admissible rows p) (events : List (List (Option A)))
    (hc : ∀ q, q∈events→compatible p q) :
    totalCost (restricted rows p) (avoidCost events)*worldCount rows≤
      totalCost rows (avoidCost events)*worldCount (restricted rows p) := by
  have hle : totalCost rows (fun w => avoidCost events (force p w))≤
      totalCost rows (avoidCost events) := by
    apply sum_mono
    intro w hw
    exact compatible_avoidCost p events hc w
  rw [force_total rows p ad] at hle
  rw [force_worlds_count rows p ad]
  calc
    _ = (fixedFactor rows p*totalCost (restricted rows p) (avoidCost events))*
      worldCount (restricted rows p) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hle

end ATG.ConditionalChoice
#print axioms ATG.ConditionalChoice.force_total
#print axioms ATG.ConditionalChoice.compatible_conditioning
#print axioms ATG.ConditionalChoice.compatible_force_preserves
#print axioms ATG.ConditionalChoice.compatible_avoidance_monotone
#print axioms ATG.ConditionalChoice.eventCount_exact
#print axioms ATG.ConditionalChoice.greedy_zero_world
#print axioms ATG.ConditionalChoice.support_union_bound
#print axioms ATG.ConditionalChoice.conditional_stage_choice
