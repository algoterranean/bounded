import PaperII
import Std.Tactic

/-! Bounded numerical advice, actual historical raw verification, and a
constructive first-conflict search.  The only unresolved computational
interface in the safety theorem is representability of the explicitly
defined bounded-menu scan by an ordinary unary native routine. -/
namespace ATG.PaperII.BatchModel

open ATG.PaperII

abbrev Raw := Word
abbrev Checker := Nat → Raw → Raw → Bool

/-- The native formula/witness words include their final marker. -/
def val : Raw → Raw → Bool := RawParser.verify

def adviceBound (m k : Nat) : Nat := (m+2)^k

def menu (m : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | k::ks => (List.range (adviceBound m k + 1)).flatMap
      (fun a => (menu m ks).map (List.cons a))

def admissible (m : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | k::ks, a::as => a ≤ adviceBound m k ∧ admissible m ks as
  | _, _ => False

theorem menu_iff (m : Nat) (ks as : List Nat) :
    as ∈ menu m ks ↔ admissible m ks as := by
  induction ks generalizing as with
  | nil => cases as <;> simp [menu,admissible]
  | cons k ks ih =>
    cases as with
    | nil => simp [menu,admissible,List.mem_flatMap]
    | cons a as =>
      simp [menu,admissible,List.mem_flatMap, List.mem_map, ih]
      omega

/-- A completely explicit polynomial cardinality bound; the exterior
exponents are the finite list entries, not internal parameters. -/
def menuExponent (ks : List Nat) := ks.foldr (fun k acc => k+1+acc) 0

theorem menu_length_le (m : Nat) (ks : List Nat) :
    (menu m ks).length ≤ (m+2)^(menuExponent ks) := by
  induction ks with
  | nil => simp [menu,menuExponent]
  | cons k ks ih =>
    have hf : ∀ xs : List Nat, ∀ a ∈ xs,
        ((menu m ks).map (List.cons a)).length = (menu m ks).length :=
      fun _ _ _=>by simp
    have hlen :
        ∀ xs : List Nat,
          (xs.flatMap (fun a => (menu m ks).map (List.cons a))).length =
            xs.length * (menu m ks).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons a xs ih =>
        simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
    have hbase : 1 ≤ (m+2)^k := by
      exact Nat.one_le_pow k (m+2) (by omega)
    have hk : adviceBound m k + 1 ≤ (m+2)^(k+1) := by
      unfold adviceBound
      rw [Nat.pow_succ]
      have hp : (m+2)^k * 2 ≤ (m+2)^k*(m+2) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    rw [menu, hlen, List.length_range]
    unfold menuExponent at *
    rw [List.foldr_cons, Nat.pow_add]
    exact Nat.mul_le_mul hk ih

/-- Recipes may use a different finite advice width and exterior exponent
list.  The collection of feasible recipes is furnished by a caller's
enumeration of actual programs; we do not identify arbitrary functions
with polynomial-time routines. -/
structure Recipe (α : Type) where
  exponents : List Nat
  eval : Nat → List Nat → α

def images {α : Type} (r : Recipe α) (m : Nat) : List α :=
  (menu m r.exponents).map (r.eval m)

theorem image_mem {α : Type} (r : Recipe α) (m : Nat) (a : List Nat)
    (ha : admissible m r.exponents a) : r.eval m a ∈ images r m := by
  unfold images
  exact List.mem_map.mpr ⟨a,(menu_iff _ _ _).2 ha,rfl⟩

theorem images_length_le {α : Type} (r : Recipe α) (m : Nat) :
    (images r m).length ≤ (m+2)^(menuExponent r.exponents) := by
  simpa [images] using menu_length_le m r.exponents

def triples (f c w : Recipe Raw) (m : Nat) : List (Raw × Raw × Raw) :=
  (images f m).flatMap (fun F =>
    (images c m).flatMap (fun C =>
      (images w m).map (fun W => (F,C,W))))

theorem triple_mem (f c w : Recipe Raw) (m : Nat)
    (a b d : List Nat)
    (ha : admissible m f.exponents a) (hb : admissible m c.exponents b)
    (hd : admissible m w.exponents d) :
    (f.eval m a, c.eval m b, w.eval m d) ∈ triples f c w m := by
  unfold triples
  refine List.mem_flatMap.mpr ⟨_,image_mem _ _ _ ha,?_⟩
  refine List.mem_flatMap.mpr ⟨_,image_mem _ _ _ hb,?_⟩
  exact List.mem_map.mpr ⟨_,image_mem _ _ _ hd,rfl⟩

def conflict (R : Checker) (m : Nat) (t : Raw × Raw × Raw) : Bool :=
  R m t.1 t.2.1 && val t.1 t.2.2

def pick {α : Type} (test : α → Bool) : List α → Option α
  | [] => none
  | x::xs => if test x then some x else pick test xs

theorem pick_valid {α : Type} (test : α → Bool) (xs : List α) (x : α)
    (h : pick test xs = some x) : x ∈ xs ∧ test x = true := by
  induction xs with
  | nil => simp [pick] at h
  | cons a xs ih =>
    by_cases ha : test a = true
    · simp [pick,ha] at h
      subst x
      exact ⟨by simp,ha⟩
    · have h' : pick test xs = some x := by simpa [pick,ha] using h
      obtain ⟨hx,hv⟩:=ih h'
      exact ⟨by simp [hx],hv⟩

theorem pick_exists {α : Type} (test : α → Bool) (xs : List α) (x : α)
    (hx : x ∈ xs) (ht : test x = true) : ∃ y, pick test xs = some y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    by_cases ha : test a = true
    · exact ⟨a,by simp [pick,ha]⟩
    · have hx' : x ∈ xs := by
        rcases List.mem_cons.mp hx with rfl | hm
        · exact False.elim (ha ht)
        · exact hm
      obtain ⟨y,hy⟩:=ih hx'
      exact ⟨y,by simpa [pick,ha] using hy⟩

/-- Executable search of all permitted advice tuples. No choice oracle,
no assumption of a uniformly bounded evaluator for varying programs. -/
def conflictFinder (R : Checker) (f c w : Recipe Raw) (m : Nat) : Raw :=
  ((pick (conflict R m) (triples f c w m)).map (fun t => t.2.2)).getD []

theorem found_conflict (R : Checker) (f c w : Recipe Raw) (m : Nat)
    (h : ∃ t ∈ triples f c w m, conflict R m t = true) :
    ∃ F C, R m F C = true ∧ val F (conflictFinder R f c w m) = true := by
  obtain ⟨t,ht,hv⟩:=h
  obtain ⟨u,hu⟩:=pick_exists _ _ _ ht hv
  obtain ⟨_,hgood⟩:=pick_valid _ _ _ hu
  unfold conflict at hgood
  have hs : R m u.1 u.2.1 = true ∧ val u.1 u.2.2 = true := by simpa only [Bool.and_eq_true] using hgood
  obtain ⟨hr,hv⟩:=hs
  exact ⟨u.1,u.2.1,hr,by simp [conflictFinder,hu,hv]⟩

/-- Exact ESNL checker safety against each fixed ordinary unary witness
producer.  The quantification over all formula and certificate words
is important: the source raw need not be selected in advance. -/
def GlobalSafety (R : Checker) (h : Nat → Nat → Raw) : Prop :=
  ∀ j, ∃ N, ∀ m ≥ N, ∀ F C,
    R m F C = true → val F (h j m) ≠ true

/-- Resource interface: bounded-menu conflict scans of the supplied
fixed program recipes must themselves occur in the actual feasible
unary witness enumeration. This is a compiler/closure obligation,
NOT a premise that the resulting advice hull is safe. -/
def SearchClosure (R : Checker) (recipes : Nat → Recipe Raw)
    (h : Nat → Nat → Raw) : Prop :=
  ∀ i j k, ∃ l, ∀ m, h l m = conflictFinder R (recipes i) (recipes j) (recipes k) m

theorem bounded_advice_safe (R : Checker) (recipes : Nat → Recipe Raw)
    (h : Nat → Nat → Raw) (safe : GlobalSafety R h) (closed : SearchClosure R recipes h)
    (i j k : Nat) :
    ∃ N, ∀ m ≥ N, ∀ a b d,
      admissible m (recipes i).exponents a →
      admissible m (recipes j).exponents b →
      admissible m (recipes k).exponents d →
      R m ((recipes i).eval m a) ((recipes j).eval m b) = true →
      val ((recipes i).eval m a) ((recipes k).eval m d) ≠ true := by
  obtain ⟨l,hl⟩:=closed i j k
  obtain ⟨N,hN⟩:=safe l
  refine ⟨N,?_⟩
  intro m hm a b d ha hb hd hR hV
  have hc : ∃ t ∈ triples (recipes i) (recipes j) (recipes k) m,
      conflict R m t = true := by
    refine ⟨_,triple_mem _ _ _ _ _ _ _ ha hb hd,?_⟩
    exact by simp [conflict,hR,hV]
  obtain ⟨F,C,hr,hv⟩:=found_conflict R _ _ _ _ hc
  exact (hN m hm F C hr) (by rw [hl]; exact hv)

/-- Standard coordinate representatives. Equality modulo U is part of
the definition; no ambient full truth of SAT is asserted. -/
def Rep {α : Type} (U : Large Nat) (recipes : Nat → Recipe α)
    (f : Nat → α) : Prop :=
  ∃ (i : Nat) (a : Nat → List Nat),
    (∀ m, admissible m (recipes i).exponents (a m)) ∧
      U.mem (fun m => f m = (recipes i).eval m (a m))

def Unbounded (U : Large Nat) : Prop := ∀ N, U.mem (fun m => N ≤ m)

/-- This is the exact model-theoretic safety conclusion of the
small-numeric-advice argument, using the historical raw checker val. -/
theorem represented_safety (R : Checker) (recipes : Nat → Recipe Raw)
    (h : Nat → Nat → Raw) (safe : GlobalSafety R h)
    (closed : SearchClosure R recipes h) (U : Large Nat) (uu : Unbounded U)
    (F C W : Nat → Raw) (rF : Rep U recipes F) (rC : Rep U recipes C)
    (rW : Rep U recipes W)
    (hR : U.mem (fun m => R m (F m) (C m) = true)) :
    ¬ U.mem (fun m => val (F m) (W m) = true) := by
  obtain ⟨i,a,ha,heF⟩:=rF
  obtain ⟨j,b,hb,heC⟩:=rC
  obtain ⟨k,d,hd,heW⟩:=rW
  obtain ⟨N,hN⟩:=bounded_advice_safe R recipes h safe closed i j k
  intro hV
  have hall := U.inter (U.inter (U.inter heF heC) heW) (U.inter (uu N) (U.inter hR hV))
  apply U.proper
  apply U.mono _ hall
  intro m hm
  have hF:=hm.1.1.1
  have hC:=hm.1.1.2
  have hW:=hm.1.2
  have hneg:=hN m hm.2.1 (a m) (b m) (d m) (ha m) (hb m) (hd m)
      (by simpa only [←hF,←hC] using hm.2.2.1)
  exact hneg (by simpa only [←hF,←hW] using hm.2.2.2)

/-- A represented numeric recipe family containing the actual
single-coordinate projection supplies every sequence in the full
polynomial magnitude cut.  Outside a U-large bound, replace it by 0. -/
theorem smallIndex_rep (U : Large Nat) (recipes : Nat → Recipe Nat)
    (proj : ∀ k, ∃ i, (recipes i).exponents = [k] ∧
      ∀ m a, (recipes i).eval m [a] = a)
    (f : Nat → Nat) (k : Nat)
    (hb : U.mem (fun m => f m ≤ adviceBound m k)) : Rep U recipes f := by
  obtain ⟨i,hi,he⟩:=proj k
  let a : Nat → List Nat := fun m => [min (f m) (adviceBound m k)]
  refine ⟨i,a,?_,?_⟩
  · intro m
    rw [hi]
    simp [a,admissible]; exact Nat.min_le_right _ _
  · apply U.mono _ hb
    intro m hm
    change f m = (recipes i).eval m [min (f m) (adviceBound m k)]
    rw [he, Nat.min_eq_left hm]

#print axioms menu_iff
#print axioms menu_length_le
#print axioms triple_mem
#print axioms found_conflict
#print axioms bounded_advice_safe
#print axioms represented_safety
#print axioms smallIndex_rep
end ATG.PaperII.BatchModel
