import Std

namespace ATG.CongruenceGluing

/-- Domains after the supplied common-name correspondence has been
identified. Local domains are a shared part plus private classes.
Only shared classes are identified by the merged domain. -/
abbrev Left (S L : Type) := S⊕L
abbrev Right (S R : Type) := S⊕R
abbrev Merged (S L R : Type) := S⊕(L⊕R)

def inLeft {S L R : Type} : Left S L→Merged S L R
  | .inl s => .inl s
  | .inr l => .inr (.inl l)

def inRight {S L R : Type} : Right S R→Merged S L R
  | .inl s => .inl s
  | .inr r => .inr (.inr r)

theorem inLeft_injective {S L R : Type} (a b : Left S L)
    (h : inLeft (R:=R) a=inLeft b) : a=b := by
  cases a <;> cases b <;> simp_all [inLeft]

theorem inRight_injective {S L R : Type} (a b : Right S R)
    (h : inRight (L:=L) a=inRight b) : a=b := by
  cases a <;> cases b <;> simp_all [inRight]

/-- Cross-side equality occurs exactly at the specified shared class.
No private value is merged with any other side. -/
theorem cross_eq {S L R : Type} (a : Left S L) (b : Right S R)
    (h : inLeft (R:=R) a=inRight b) :
    ∃ s : S, a=Sum.inl s ∧ b=Sum.inl s := by
  cases a <;> cases b <;> simp_all [inLeft,inRight]

theorem list_map_inj {A B : Type} (f : A→B) (inj : ∀ a b, f a=f b→a=b)
    (xs ys : List A) (h : xs.map f=ys.map f) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have he := List.cons.inj h
      rw [inj a b he.1,ih ys he.2]

/-- Equality of transported argument tuples forces all arguments into
the common side, with the very same shared tuple. The empty tuple
(constants) is included. -/
theorem cross_args {S L R : Type} (xs : List (Left S L))
    (ys : List (Right S R)) (h : xs.map inLeft=ys.map inRight) :
    ∃ zs : List S, xs=zs.map Sum.inl ∧ ys=zs.map Sum.inl := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons b ys => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have he := List.cons.inj h
      obtain ⟨s,ha,hb⟩ := cross_eq a b he.1
      obtain ⟨zs,hxs,hys⟩ := ih ys he.2
      exact ⟨s::zs,by simp [ha,hxs],by simp [hb,hys]⟩

/-- Finite partial function and relation tables. Arity is carried by
the actual argument list; no uninstantiated application is required. -/
structure OpEntry (F D : Type) where
  symbol : F
  args : List D
  value : D

structure RelEntry (P D : Type) where
  symbol : P
  args : List D
  truth : Bool

def mapOp {F A B : Type} (embed : A→B) (e : OpEntry F A) : OpEntry F B :=
  ⟨e.symbol,e.args.map embed,embed e.value⟩

def mapRel {P A B : Type} (embed : A→B) (e : RelEntry P A) : RelEntry P B :=
  ⟨e.symbol,e.args.map embed,e.truth⟩

def opConsistent {F D : Type} (table : List (OpEntry F D)) : Prop :=
  ∀ a, a∈table → ∀ b, b∈table →
    a.symbol=b.symbol → a.args=b.args → a.value=b.value

def relConsistent {P D : Type} (table : List (RelEntry P D)) : Prop :=
  ∀ a, a∈table → ∀ b, b∈table →
    a.symbol=b.symbol → a.args=b.args → a.truth=b.truth

/-- A shared-input collision must have the same shared output class;
private outputs cannot silently become identified by this gluing. -/
def opCompatible {F S L R : Type} (left : List (OpEntry F (Left S L)))
    (right : List (OpEntry F (Right S R))) : Prop :=
  ∀ a, a∈left → ∀ b, b∈right → a.symbol=b.symbol →
    ∀ zs : List S, a.args=zs.map Sum.inl → b.args=zs.map Sum.inl →
      ∃ s : S, a.value=Sum.inl s ∧ b.value=Sum.inl s

def relCompatible {P S L R : Type} (left : List (RelEntry P (Left S L)))
    (right : List (RelEntry P (Right S R))) : Prop :=
  ∀ a, a∈left → ∀ b, b∈right → a.symbol=b.symbol →
    ∀ zs : List S, a.args=zs.map Sum.inl → b.args=zs.map Sum.inl →
      a.truth=b.truth

theorem op_map_consistent {F A B : Type} (embed : A→B)
    (inj : ∀ a b, embed a=embed b→a=b)
    (table : List (OpEntry F A)) (hc : opConsistent table) :
    opConsistent (table.map (mapOp embed)) := by
  intro a ha b hb hs ht
  obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
  obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
  exact congrArg embed (hc a' ha' b' hb' hs (list_map_inj embed inj _ _ ht))

theorem rel_map_consistent {P A B : Type} (embed : A→B)
    (inj : ∀ a b, embed a=embed b→a=b)
    (table : List (RelEntry P A)) (hc : relConsistent table) :
    relConsistent (table.map (mapRel embed)) := by
  intro a ha b hb hs ht
  obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
  obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
  exact hc a' ha' b' hb' hs (list_map_inj embed inj _ _ ht)

/-- Build the actual merged finite table by transporting and appending
the two local tables. -/
def glueOps {F S L R : Type} (left : List (OpEntry F (Left S L)))
    (right : List (OpEntry F (Right S R))) :
    List (OpEntry F (Merged S L R)) :=
  left.map (mapOp inLeft) ++ right.map (mapOp inRight)

def glueRels {P S L R : Type} (left : List (RelEntry P (Left S L)))
    (right : List (RelEntry P (Right S R))) :
    List (RelEntry P (Merged S L R)) :=
  left.map (mapRel inLeft) ++ right.map (mapRel inRight)

/-- Strong gluing theorem for partial function tables. All competing
cross-side definitions arise on shared input arguments exactly. -/
theorem glueOps_consistent {F S L R : Type} (left : List (OpEntry F (Left S L)))
    (right : List (OpEntry F (Right S R)))
    (hl : opConsistent left) (hr : opConsistent right)
    (compat : opCompatible left right) :
    opConsistent (glueOps left right) := by
  have hleft := op_map_consistent (inLeft (R:=R)) inLeft_injective left hl
  have hright := op_map_consistent (inRight (L:=L)) inRight_injective right hr
  have cross : ∀ a, a∈left.map (mapOp inLeft) →
      ∀ b, b∈right.map (mapOp inRight) →
      a.symbol=b.symbol → a.args=b.args → a.value=b.value := by
    intro a ha b hb hs ht
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
    obtain ⟨zs,hz1,hz2⟩ := cross_args a'.args b'.args ht
    obtain ⟨s,hv1,hv2⟩ := compat a' ha' b' hb' hs zs hz1 hz2
    change inLeft a'.value=inRight b'.value
    rw [hv1,hv2]
    rfl
  intro a ha b hb hs ht
  rcases List.mem_append.mp ha with ha|ha <;>
    rcases List.mem_append.mp hb with hb|hb
  · exact hleft a ha b hb hs ht
  · exact cross a ha b hb hs ht
  · exact (cross b hb a ha hs.symm ht.symm).symm
  · exact hright a ha b hb hs ht

/-- The corresponding exact relation consistency theorem. -/
theorem glueRels_consistent {P S L R : Type} (left : List (RelEntry P (Left S L)))
    (right : List (RelEntry P (Right S R)))
    (hl : relConsistent left) (hr : relConsistent right)
    (compat : relCompatible left right) :
    relConsistent (glueRels left right) := by
  have hleft := rel_map_consistent (inLeft (R:=R)) inLeft_injective left hl
  have hright := rel_map_consistent (inRight (L:=L)) inRight_injective right hr
  have cross : ∀ a, a∈left.map (mapRel inLeft) →
      ∀ b, b∈right.map (mapRel inRight) →
      a.symbol=b.symbol → a.args=b.args → a.truth=b.truth := by
    intro a ha b hb hs ht
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
    obtain ⟨zs,hz1,hz2⟩ := cross_args a'.args b'.args ht
    exact compat a' ha' b' hb' hs zs hz1 hz2
  intro a ha b hb hs ht
  rcases List.mem_append.mp ha with ha|ha <;>
    rcases List.mem_append.mp hb with hb|hb
  · exact hleft a ha b hb hs ht
  · exact cross a ha b hb hs ht
  · exact (cross b hb a ha hs.symm ht.symm).symm
  · exact hright a ha b hb hs ht

/-- For this strong gluing representation, the shared-output
compatibility condition is also necessary, not just sufficient. -/
theorem glueOps_requires_compatibility {F S L R : Type}
    (left : List (OpEntry F (Left S L)))
    (right : List (OpEntry F (Right S R)))
    (hc : opConsistent (glueOps left right)) :
    opCompatible left right := by
  intro a ha b hb hs zs hza hzb
  have ha' : mapOp (inLeft (R:=R)) a∈glueOps left right :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have hb' : mapOp (inRight (L:=L)) b∈glueOps left right :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b,hb,rfl⟩))
  have ht : (mapOp (inLeft (R:=R)) a).args=(mapOp (inRight (L:=L)) b).args := by
    change a.args.map inLeft=b.args.map inRight
    rw [hza,hzb,List.map_map,List.map_map]
    rfl
  exact cross_eq a.value b.value (hc _ ha' _ hb' hs ht)

/-- Function lookup on a finite supplied table, with an arbitrary
default on unrecorded applications. It does not assert universal
axioms on the previously unrecorded tuples. -/
def opLookup {F D : Type} [DecidableEq F] [DecidableEq D]
    (default : D) (table : List (OpEntry F D)) (f : F) (args : List D) : D :=
  match table with
  | [] => default
  | a::rest =>
    if a.symbol=f ∧ a.args=args then a.value else opLookup default rest f args

def relLookup {P D : Type} [DecidableEq P] [DecidableEq D]
    (table : List (RelEntry P D)) (p : P) (args : List D) : Bool :=
  match table with
  | [] => false
  | a::rest =>
    if a.symbol=p ∧ a.args=args then a.truth else relLookup rest p args

/-- Arbitrary total completion by lookup preserves every recorded
application in a consistent partial table. -/
theorem opLookup_record {F D : Type} [DecidableEq F] [DecidableEq D]
    (default : D) (table : List (OpEntry F D)) (hc : opConsistent table)
    (entry : OpEntry F D) (he : entry∈table) :
    opLookup default table entry.symbol entry.args=entry.value := by
  induction table with
  | nil => simp at he
  | cons a rest ih =>
    by_cases h : a.symbol=entry.symbol ∧ a.args=entry.args
    · rw [opLookup,if_pos h]
      exact hc a (by simp) entry he h.1 h.2
    · rw [opLookup,if_neg h]
      have her : entry∈rest := by
        rcases List.mem_cons.mp he with he|he
        · exact False.elim (h (by simp [he]))
        · exact he
      exact ih (fun x hx y hy => hc x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) her

theorem relLookup_record {P D : Type} [DecidableEq P] [DecidableEq D]
    (table : List (RelEntry P D)) (hc : relConsistent table)
    (entry : RelEntry P D) (he : entry∈table) :
    relLookup table entry.symbol entry.args=entry.truth := by
  induction table with
  | nil => simp at he
  | cons a rest ih =>
    by_cases h : a.symbol=entry.symbol ∧ a.args=entry.args
    · rw [relLookup,if_pos h]
      exact hc a (by simp) entry he h.1 h.2
    · rw [relLookup,if_neg h]
      have her : entry∈rest := by
        rcases List.mem_cons.mp he with he|he
        · exact False.elim (h (by simp [he]))
        · exact he
      exact ih (fun x hx y hy => hc x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) her

/-- Actual named ground-term application records: the result name
and all argument names are supplied, not recomputed externally. -/
structure GroundApp (T F : Type) where
  symbol : F
  args : List T
  result : T

def appEntry {T F D : Type} (value : T→D) (a : GroundApp T F) : OpEntry F D :=
  ⟨a.symbol,a.args.map value,value a.result⟩

/-- A total completion of the merged table preserves every supplied
local application equation on its named value classes. -/
theorem app_preserved {T F A B : Type} [DecidableEq F] [DecidableEq B]
    (value : T→A) (embed : A→B) (localTable : List (OpEntry F A))
    (merged : List (OpEntry F B)) (default : B) (hc : opConsistent merged)
    (incl : ∀ e, e∈localTable → mapOp embed e∈merged)
    (a : GroundApp T F) (record : appEntry value a∈localTable) :
    opLookup default merged a.symbol (a.args.map (embed ∘ value)) =
      embed (value a.result) := by
  have h := opLookup_record default merged hc (mapOp embed (appEntry value a))
    (incl _ record)
  change opLookup default merged a.symbol ((a.args.map value).map embed)=
    embed (value a.result) at h
  simpa only [List.map_map] using h

/-- Ground formulas over names of already evaluated terms. Application
records separately check that these named terms have their true
partial-table values. No quantifiers or uninstantiated axioms occur. -/
inductive GroundFormula (T P : Type) where
  | equal (a b : T)
  | rel (p : P) (args : List T)
  | not (f : GroundFormula T P)
  | and (f g : GroundFormula T P)
  | or (f g : GroundFormula T P)

def formulaEval {T P D : Type} [DecidableEq D] (value : T→D)
    (rel : P→List D→Bool) : GroundFormula T P→Bool
  | .equal a b => decide (value a=value b)
  | .rel p args => rel p (args.map value)
  | .not f => !(formulaEval value rel f)
  | .and f g => formulaEval value rel f && formulaEval value rel g
  | .or f g => formulaEval value rel f || formulaEval value rel g

/-- Every relation atom in a checked formula must have a local table
record. Equalities/disequalities are checked by the named value classes. -/
def recorded {T P D : Type} (value : T→D)
    (table : List (RelEntry P D)) : GroundFormula T P→Prop
  | .equal _ _ => True
  | .rel p args => ∃ b, (⟨p,args.map value,b⟩ : RelEntry P D)∈table
  | .not f => recorded value table f
  | .and f g => recorded value table f ∧ recorded value table g
  | .or f g => recorded value table f ∧ recorded value table g

/-- Exact preservation of every recorded local ground formula under
an injective embedding into a consistent merged table. No Boolean
disjunction is replaced by a single chosen equality. -/
theorem formula_preserved {T P A B : Type} [DecidableEq P]
    [DecidableEq A] [DecidableEq B]
    (value : T→A) (embed : A→B)
    (inj : ∀ a b, embed a=embed b→a=b)
    (localTable : List (RelEntry P A)) (merged : List (RelEntry P B))
    (hl : relConsistent localTable) (hm : relConsistent merged)
    (incl : ∀ e, e∈localTable → mapRel embed e∈merged)
    (f : GroundFormula T P) (rec : recorded value localTable f) :
    formulaEval value (relLookup localTable) f =
      formulaEval (embed ∘ value) (relLookup merged) f := by
  induction f with
  | equal a b =>
    change decide (value a=value b)=decide (embed (value a)=embed (value b))
    by_cases h : value a=value b
    · simp [h]
    · have hn : embed (value a)≠embed (value b) := fun he => h (inj _ _ he)
      simp [h,hn]
  | rel p args =>
    obtain ⟨b,hb⟩ := rec
    have hlocal := relLookup_record localTable hl ⟨p,args.map value,b⟩ hb
    have hmerged := relLookup_record merged hm
      (mapRel embed ⟨p,args.map value,b⟩) (incl _ hb)
    change relLookup localTable p (args.map value)=b at hlocal
    change relLookup merged p ((args.map value).map embed)=b at hmerged
    change relLookup localTable p (args.map value)=
      relLookup merged p (args.map (embed ∘ value))
    rw [hlocal,← List.map_map,hmerged]
  | not f ih =>
    simp only [formulaEval]
    rw [ih rec]
  | and f g ihf ihg =>
    simp only [formulaEval]
    obtain ⟨hf,hg⟩ := rec
    rw [ihf hf,ihg hg]
  | or f g ihf ihg =>
    simp only [formulaEval]
    obtain ⟨hf,hg⟩ := rec
    rw [ihf hf,ihg hg]

/-- Both local lists of supplied formulas preserve their Boolean
truth simultaneously in the same glued relation interpretation. -/
theorem glue_formula_truth {T P S L R : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] [DecidableEq R]
    (vL : T→Left S L) (vR : T→Right S R)
    (left : List (RelEntry P (Left S L))) (right : List (RelEntry P (Right S R)))
    (hl : relConsistent left) (hr : relConsistent right)
    (compat : relCompatible left right)
    (fL fR : GroundFormula T P)
    (recL : recorded vL left fL) (recR : recorded vR right fR)
    (satL : formulaEval vL (relLookup left) fL=true)
    (satR : formulaEval vR (relLookup right) fR=true) :
    formulaEval (inLeft ∘ vL) (relLookup (glueRels left right)) fL=true ∧
      formulaEval (inRight ∘ vR) (relLookup (glueRels left right)) fR=true := by
  have hc := glueRels_consistent left right hl hr compat
  have hL := formula_preserved vL (inLeft (R:=R)) inLeft_injective
    left (glueRels left right) hl hc (fun e he =>
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e,he,rfl⟩))) fL recL
  have hR := formula_preserved vR (inRight (L:=L)) inRight_injective
    right (glueRels left right) hr hc (fun e he =>
      List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,he,rfl⟩))) fR recR
  exact ⟨hL.symm.trans satL,hR.symm.trans satR⟩

/-- Names mentioned by a supplied whole ground formula. -/
def mentions {T P : Type} : GroundFormula T P→List T
  | .equal a b => [a,b]
  | .rel _ args => args
  | .not f => mentions f
  | .and f g => mentions f++mentions g
  | .or f g => mentions f++mentions g

theorem map_agree {T D : Type} (f g : T→D) (xs : List T)
    (h : ∀ a, a∈xs → f a=g a) : xs.map f=xs.map g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,h a (by simp)]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem formula_value_agree {T P D : Type} [DecidableEq D]
    (v w : T→D) (rel : P→List D→Bool) (f : GroundFormula T P)
    (h : ∀ a, a∈mentions f → v a=w a) :
    formulaEval v rel f=formulaEval w rel f := by
  induction f with
  | equal a b =>
    simp only [formulaEval,h a (by simp [mentions]),h b (by simp [mentions])]
  | rel p args =>
    simp only [formulaEval]
    rw [map_agree v w args h]
  | not f ih =>
    simp only [formulaEval]
    rw [ih h]
  | and f g ihf ihg =>
    simp only [formulaEval]
    rw [ihf (fun a ha => h a (List.mem_append.mpr (Or.inl ha))),
      ihg (fun a ha => h a (List.mem_append.mpr (Or.inr ha)))]
  | or f g ihf ihg =>
    simp only [formulaEval]
    rw [ihf (fun a ha => h a (List.mem_append.mpr (Or.inl ha))),
      ihg (fun a ha => h a (List.mem_append.mpr (Or.inr ha)))]

/-- One common global valuation of all named terms. Shared names must
agree after the supplied interface relabeling, so using the left value
on an overlap does not alter the right-side class. -/
def globalValue {T S L R : Type} [DecidableEq T]
    (leftNames : List T) (vL : T→Left S L) (vR : T→Right S R) :
    T→Merged S L R :=
  fun a => if a∈leftNames then inLeft (vL a) else inRight (vR a)

theorem global_left {T S L R : Type} [DecidableEq T]
    (leftNames : List T) (vL : T→Left S L) (vR : T→Right S R)
    (a : T) (ha : a∈leftNames) :
    globalValue leftNames vL vR a=inLeft (vL a) := by simp [globalValue,ha]

theorem global_right {T S L R : Type} [DecidableEq T]
    (leftNames rightNames : List T) (vL : T→Left S L) (vR : T→Right S R)
    (shared : ∀ a, a∈leftNames → a∈rightNames → inLeft (vL a)=inRight (vR a))
    (a : T) (ha : a∈rightNames) :
    globalValue leftNames vL vR a=inRight (vR a) := by
  by_cases h : a∈leftNames
  · rw [globalValue,if_pos h]
    exact shared a h ha
  · simp [globalValue,h]

/-- Both whole local formulas are true under ONE merged named
valuation and ONE merged relation interpretation, not merely under
two unrelated transported valuations. -/
theorem global_formula_truth {T P S L R : Type} [DecidableEq T] [DecidableEq P]
    [DecidableEq S] [DecidableEq L] [DecidableEq R]
    (leftNames rightNames : List T) (vL : T→Left S L) (vR : T→Right S R)
    (shared : ∀ a, a∈leftNames → a∈rightNames → inLeft (vL a)=inRight (vR a))
    (left : List (RelEntry P (Left S L))) (right : List (RelEntry P (Right S R)))
    (hl : relConsistent left) (hr : relConsistent right)
    (compat : relCompatible left right)
    (fL fR : GroundFormula T P)
    (namesL : ∀ a, a∈mentions fL → a∈leftNames)
    (namesR : ∀ a, a∈mentions fR → a∈rightNames)
    (recL : recorded vL left fL) (recR : recorded vR right fR)
    (satL : formulaEval vL (relLookup left) fL=true)
    (satR : formulaEval vR (relLookup right) fR=true) :
    let v := globalValue leftNames vL vR
    formulaEval v (relLookup (glueRels left right)) fL=true ∧
      formulaEval v (relLookup (glueRels left right)) fR=true := by
  obtain ⟨hL,hR⟩ := glue_formula_truth vL vR left right hl hr compat fL fR recL recR satL satR
  have h1 := formula_value_agree (globalValue leftNames vL vR) (inLeft ∘ vL)
    (relLookup (glueRels left right)) fL
    (fun a ha => global_left leftNames vL vR a (namesL a ha))
  have h2 := formula_value_agree (globalValue leftNames vL vR) (inRight ∘ vR)
    (relLookup (glueRels left right)) fR
    (fun a ha => global_right leftNames rightNames vL vR shared a (namesR a ha))
  exact ⟨h1.trans hL,h2.trans hR⟩

/-- Every checked local application record remains an actual
equation for the common global value assignment, provided its names
are in the local bag. -/
theorem application_value_agree {T F D : Type} [DecidableEq F] [DecidableEq D]
    (v w : T→D) (default : D) (table : List (OpEntry F D)) (a : GroundApp T F)
    (hargs : ∀ n, n∈a.args → v n=w n) (hresult : v a.result=w a.result)
    (hw : opLookup default table a.symbol (a.args.map w)=w a.result) :
    opLookup default table a.symbol (a.args.map v)=v a.result := by
  rw [map_agree v w a.args hargs,hresult]
  exact hw

theorem global_application_truth {T F S L R : Type}
    [DecidableEq T] [DecidableEq F] [DecidableEq S] [DecidableEq L] [DecidableEq R]
    (leftNames rightNames : List T) (vL : T→Left S L) (vR : T→Right S R)
    (shared : ∀ a, a∈leftNames → a∈rightNames → inLeft (vL a)=inRight (vR a))
    (left : List (OpEntry F (Left S L))) (right : List (OpEntry F (Right S R)))
    (hl : opConsistent left) (hr : opConsistent right)
    (compat : opCompatible left right) (default : Merged S L R)
    (aL aR : GroundApp T F)
    (namesL : ∀ n, n∈aL.args → n∈leftNames) (resL : aL.result∈leftNames)
    (namesR : ∀ n, n∈aR.args → n∈rightNames) (resR : aR.result∈rightNames)
    (recL : appEntry vL aL∈left) (recR : appEntry vR aR∈right) :
    let v := globalValue leftNames vL vR
    opLookup default (glueOps left right) aL.symbol (aL.args.map v)=v aL.result ∧
      opLookup default (glueOps left right) aR.symbol (aR.args.map v)=v aR.result := by
  have hc := glueOps_consistent left right hl hr compat
  have hL := app_preserved vL (inLeft (R:=R)) left (glueOps left right) default hc
    (fun e he => List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨e,he,rfl⟩))) aL recL
  have hR := app_preserved vR (inRight (L:=L)) right (glueOps left right) default hc
    (fun e he => List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,he,rfl⟩))) aR recR
  exact ⟨application_value_agree (globalValue leftNames vL vR) (inLeft ∘ vL)
    default (glueOps left right) aL (fun n hn => global_left _ _ _ n (namesL n hn))
    (global_left _ _ _ _ resL) hL,
    application_value_agree (globalValue leftNames vL vR) (inRight ∘ vR)
    default (glueOps left right) aR
    (fun n hn => global_right _ _ _ _ shared n (namesR n hn))
    (global_right _ _ _ _ shared _ resR) hR⟩

end ATG.CongruenceGluing
#print axioms ATG.CongruenceGluing.global_application_truth
#print axioms ATG.CongruenceGluing.global_formula_truth
#print axioms ATG.CongruenceGluing.glue_formula_truth
#print axioms ATG.CongruenceGluing.app_preserved
#print axioms ATG.CongruenceGluing.glueOps_consistent
#print axioms ATG.CongruenceGluing.glueRels_consistent
#print axioms ATG.CongruenceGluing.glueOps_requires_compatibility
#print axioms ATG.CongruenceGluing.opLookup_record
