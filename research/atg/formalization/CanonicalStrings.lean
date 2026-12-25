import NonstandardStrings

/-! Canonical finite-set strings on the actual polynomial initial cut.
Raw Boolean lists are trimmed to remove all trailing zero bits. -/
namespace ATG.CanonicalStrings
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section

def trim : List Bool → List Bool
  | [] => []
  | a :: l => match trim l with
    | [] => if a then [true] else []
    | b :: r => a :: b :: r

def Canon (l : List Bool) : Prop := l = [] ∨ l.getLast? = some true

theorem trim_length (l : List Bool) : (trim l).length ≤ l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : trim l with
    | nil => cases a <;> simp [trim,h]
    | cons b r => simp [trim,h] at ih ⊢; omega

theorem trim_canon (l : List Bool) : Canon (trim l) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    cases h : trim l with
    | nil => cases a <;> simp [Canon,trim,h]
    | cons b r =>
      rw [h] at ih
      simp [Canon] at ih
      simp [Canon,trim,h,ih]

theorem trim_of_canon (l : List Bool) (h : Canon l) : trim l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil =>
      cases a <;> simp [Canon, trim] at h ⊢
    | cons b r =>
      have ht : Canon (b :: r) := by
        simp [Canon] at h ⊢
        exact h
      rw [trim, ih ht]

theorem trim_idempotent (l : List Bool) : trim (trim l) = trim l :=
  trim_of_canon _ (trim_canon _)

theorem rawBit_cons_zero (a : Bool) (l : List Bool) :
    rawBit 0 (a::l) ↔ a = true := by rfl

theorem rawBit_cons_succ (a : Bool) (l : List Bool) (i : Nat) :
    rawBit (i+1) (a::l) ↔ rawBit i l := by rfl

theorem trim_bit (l : List Bool) (i : Nat) : rawBit i (trim l) ↔ rawBit i l := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases h : trim l with
    | nil =>
      cases a <;> cases i with
      | zero => simp [trim,h,rawBit]
      | succ i => simpa [trim,h,rawBit] using ih i
    | cons b r =>
      cases i with
      | zero => simp [trim,h,rawBit]
      | succ i =>
        simpa [trim,h,rawBit] using ih i

theorem rawBit_lt {l : List Bool} {i : Nat} (h : rawBit i l) : i < l.length := by
  by_contra hn
  have hx : l[i]? = none := List.getElem?_eq_none (by omega)
  simp [rawBit,hx] at h

theorem last_bit_of_canon (l : List Bool) (h : Canon l) (hn : l ≠ []) :
    rawBit (l.length-1) l := by
  have hlast : l.getLast? = some true := h.resolve_left hn
  unfold rawBit
  rw [← List.getLast?_eq_getElem?]
  simp [hlast]

theorem canon_ext {l r : List Bool} (hl : Canon l) (hr : Canon r)
    (h : ∀ i, rawBit i l ↔ rawBit i r) : l = r := by
  have hlen : l.length = r.length := by
    apply Nat.le_antisymm
    · by_cases h0 : l = []
      · simp [h0]
      · have := rawBit_lt ((h (l.length-1)).mp (last_bit_of_canon l hl h0))
        have hp : l.length ≠ 0 := by simpa using h0
        omega
    · by_cases h0 : r = []
      · simp [h0]
      · have := rawBit_lt ((h (r.length-1)).mpr (last_bit_of_canon r hr h0))
        have hp : r.length ≠ 0 := by simpa using h0
        omega
  apply List.ext_getElem hlen
  intro i hi hj
  have hb := h i
  simp only [rawBit, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at hb
  cases ha : l[i] <;> cases hc : r[i] <;> simp_all

/-- Trim the actual quotient, not a newly postulated canonical length. -/
def trimS (s : S) : S :=
  Quotient.liftOn s (fun f => ofStrings (fun i => trim (f i)))
    (by
      intro f g h
      apply Quotient.sound
      exact h.mono fun i hi => congrArg trim hi)

def CanonS (s : S) : Prop := trimS s = s

theorem canonS_rep (f : Nat → List Bool) :
    CanonS (ofStrings f) ↔ ∀ᶠ i in (U : Filter Nat), Canon (f i) := by
  change ofStrings (fun i => trim (f i)) = ofStrings f ↔ _
  rw [str_seq_eq]
  constructor
  · intro h
    exact h.mono fun i hi => hi ▸ trim_canon (f i)
  · intro h
    exact h.mono fun i hi => trim_of_canon _ hi

theorem trimS_canon (s : S) : CanonS (trimS s) := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep s
  exact (canonS_rep _).mpr (Filter.Eventually.of_forall fun i => trim_canon (f i))

theorem trimS_length (s : S) : leM (Len (trimS s)) (Len s) := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep s
  exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun i => trim_length (f i))

theorem trimS_bit (a : M) (s : S) : Bit a (trimS s) ↔ Bit a s := by
  obtain ⟨f,rfl⟩ := exists_seq a
  obtain ⟨g,rfl⟩ := Quotient.exists_rep s
  constructor
  · intro h; exact h.mono fun i hi => (trim_bit (g i) (f i)).mp hi
  · intro h; exact h.mono fun i hi => (trim_bit (g i) (f i)).mpr hi

theorem bit_lt_length (a : M) (s : S) (h : Bit a s) : ltM a (Len s) := by
  obtain ⟨f,rfl⟩ := exists_seq a
  obtain ⟨g,rfl⟩ := Quotient.exists_rep s
  exact (ltM_seq _ _).mpr (h.mono fun i hi => rawBit_lt hi)

theorem canonS_ext {a b : S} (ha : CanonS a) (hb : CanonS b)
    (h : ∀ x : M, Bit x a ↔ Bit x b) : a = b := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep a
  obtain ⟨g,rfl⟩ := Quotient.exists_rep b
  have hforall : ∀ᶠ i in (U : Filter Nat), ∀ x : Nat, rawBit x (f i) ↔ rawBit x (g i) := by
    apply (eventually_forall_choice _).mpr
    intro j
    have hj := h (ofSeq j)
    change (∀ᶠ i in (U : Filter Nat), rawBit (j i) (f i)) ↔
      (∀ᶠ i in (U : Filter Nat), rawBit (j i) (g i)) at hj
    exact (Filter.eventually_and.mpr ⟨
      Ultrafilter.eventually_imp.mpr hj.mp, Ultrafilter.eventually_imp.mpr hj.mpr⟩).mono fun _ hi => ⟨hi.1,hi.2⟩
  apply str_seq_eq _ _ |>.mpr
  exact (((canonS_rep _).mp ha).and (((canonS_rep _).mp hb).and hforall)).mono
    fun i hi => canon_ext hi.1 hi.2.1 hi.2.2

theorem leM_trans {a b c : M} (h : leM a b) (h' : leM b c) : leM a c := by
  obtain ⟨f,rfl⟩ := exists_seq a
  obtain ⟨g,rfl⟩ := exists_seq b
  obtain ⟨k,rfl⟩ := exists_seq c
  exact (leM_seq _ _).mpr (((leM_seq _ _).mp h).and ((leM_seq _ _).mp h') |>.mono
    fun _ hi => hi.1.trans hi.2)

theorem leM_refl (a : M) : leM a a := by
  obtain ⟨f,rfl⟩ := exists_seq a
  exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun _ => Nat.le_refl _)

theorem canon_last (s : S) (hs : CanonS s) (hn : Len s ≠ standard 0) :
    ∃ x : M, addM x (standard 1) = Len s ∧ Bit x s := by
  obtain ⟨g,rfl⟩ := Quotient.exists_rep s
  change ofSeq (fun i => (g i).length) ≠ ofSeq (fun _ => 0) at hn
  have he : ∀ᶠ i in (U : Filter Nat), (g i).length ≠ 0 :=
    Ultrafilter.eventually_not.mpr (fun h => hn ((seq_eq _ _).mpr h))
  refine ⟨ofSeq (fun i => (g i).length-1), ?_, ?_⟩
  · rw [show standard 1 = ofSeq (fun _ => 1) by rfl,addM_seq]
    exact (seq_eq _ _).mpr (he.mono fun _ h => by omega)
  · exact (he.and ((canonS_rep _).mp hs)).mono (fun i hi =>
      last_bit_of_canon (g i) hi.2 (by intro h; simp [h] at hi))

/-- Cut canonical strings: every represented set has canonical length in the cut. -/
def CStr := { s : S // CanonS s ∧ Poly (Len s) }

def canonicalCut : ATG.TwoSorted.Model where
  Num := {a : M // Poly a}
  Str := CStr
  zero := ⟨standard 0,std_poly 0⟩
  one := ⟨standard 1,std_poly 1⟩
  add := fun a b => ⟨addM a.val b.val,poly_add a.property b.property⟩
  mul := fun a b => ⟨mulM a.val b.val,poly_mul a.property b.property⟩
  length := fun s => ⟨Len s.val,s.property.2⟩
  le := fun a b => leM a.val b.val
  bit := fun a s => Bit a.val s.val

def canonicalInclusion : ATG.TwoSorted.InitialEmbedding canonicalCut ambient where
  num := Subtype.val
  str := Subtype.val
  num_injective := fun {_ _} h => Subtype.ext h
  str_injective := fun {_ _} h => Subtype.ext h
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_length := fun _ => rfl
  map_le := fun _ _ => Iff.rfl
  map_bit := fun _ _ => Iff.rfl
  num_initial := fun a y h => ⟨⟨y,poly_initial a.property h⟩,rfl⟩

theorem canonical_absoluteness (p : ATG.TwoSorted.Formula)
    (n : ATG.TwoSorted.NEnv canonicalCut) (s : ATG.TwoSorted.SEnv canonicalCut) :
    ATG.TwoSorted.Eval canonicalCut n s p ↔
      ATG.TwoSorted.Eval ambient (canonicalInclusion.nImage n) (canonicalInclusion.sImage s) p :=
  canonicalInclusion.bounded_absoluteness p n s

theorem canonical_comprehension (p : ATG.TwoSorted.Formula)
    (n : ATG.TwoSorted.NEnv canonicalCut) (s : ATG.TwoSorted.SEnv canonicalCut) (b : canonicalCut.Num) :
    ∃ t : canonicalCut.Str, canonicalCut.le (canonicalCut.length t) b ∧ ∀ x : canonicalCut.Num,
      canonicalCut.bit x t ↔ (canonicalCut.le x b ∧ x ≠ b) ∧
        ATG.TwoSorted.Eval canonicalCut (ATG.TwoSorted.push x n) s p := by
  obtain ⟨t,ht,hb⟩ := ambient_comprehension p (canonicalInclusion.nImage n) (canonicalInclusion.sImage s) b.val
  have hle : leM (Len (trimS t)) b.val := ht ▸ trimS_length t
  have hp : Poly (Len (trimS t)) := poly_initial b.property hle
  refine ⟨⟨trimS t,trimS_canon t,hp⟩,hle,?_⟩
  intro x
  change Bit x.val (trimS t) ↔ (leM x.val b.val ∧ x ≠ b) ∧ _
  rw [trimS_bit,hb x.val]
  have he := (canonical_absoluteness p (ATG.TwoSorted.push x n) s).symm
  rw [canonicalInclusion.push_image] at he
  change (ATG.TwoSorted.Eval ambient (ATG.TwoSorted.push x.val (canonicalInclusion.nImage n)) (canonicalInclusion.sImage s) p ↔ _) at he
  unfold ltM
  exact and_congr (and_congr Iff.rfl (not_congr ⟨Subtype.ext,congrArg Subtype.val⟩)) he

theorem cut_bit_bound (x : canonicalCut.Num) (s : canonicalCut.Str)
    (h : canonicalCut.bit x s) :
    canonicalCut.le x (canonicalCut.length s) ∧ x ≠ canonicalCut.length s := by
  have hb := bit_lt_length x.val s.val h
  exact ⟨hb.1, fun he => hb.2 (congrArg Subtype.val he)⟩

theorem cut_last_bit (s : canonicalCut.Str) (hn : canonicalCut.length s ≠ canonicalCut.zero) :
    ∃ x : canonicalCut.Num, canonicalCut.add x canonicalCut.one = canonicalCut.length s ∧
      canonicalCut.bit x s := by
  obtain ⟨x,hx,hb⟩ := canon_last s.val s.property.1 (fun h => hn (Subtype.ext h))
  have hp := poly_initial s.property.2 (bit_lt_length x s.val hb).1
  exact ⟨⟨x,hp⟩,Subtype.ext hx,hb⟩

theorem cut_extensionality (a b : canonicalCut.Str)
    (h : ∀ x : canonicalCut.Num, canonicalCut.bit x a ↔ canonicalCut.bit x b) : a = b := by
  apply Subtype.ext
  apply canonS_ext a.property.1 b.property.1
  intro x
  constructor
  · intro hx
    have hp := poly_initial a.property.2 (bit_lt_length x a.val hx).1
    exact (h ⟨x,hp⟩).mp hx
  · intro hx
    have hp := poly_initial b.property.2 (bit_lt_length x b.val hx).1
    exact (h ⟨x,hp⟩).mpr hx

/- Literal 2-BASIC numeric axioms from Cook--Nguyen Fig. 5.1,
using the shared bounded grammar and strict order defined from ≤ and ≠.
B12's bounded witness is the innermost de Bruijn index 0. -/
namespace Basic
open ATG.TwoSorted
def x : NTerm := .var 0
def y : NTerm := .var 1
def succ (a : NTerm) : NTerm := .add a .one
def lt (a b : NTerm) : Formula := .and (.le a b) (.not (.eq a b))
def iffF (a b : Formula) : Formula := .and (.implies a b) (.implies b a)
def B1 : Formula := .not (.eq (succ x) .zero)
def B2 : Formula := .implies (.eq (succ x) (succ y)) (.eq x y)
def B3 : Formula := .eq (.add x .zero) x
def B4 : Formula := .eq (.add x (succ y)) (succ (.add x y))
def B5 : Formula := .eq (.mul x .zero) .zero
def B6 : Formula := .eq (.mul x (succ y)) (.add (.mul x y) x)
def B7 : Formula := .implies (.and (.le x y) (.le y x)) (.eq x y)
def B8 : Formula := .le x (.add x y)
def B9 : Formula := .le .zero x
def B10 : Formula := .or (.le x y) (.le y x)
def B11 : Formula := iffF (.le x y) (lt x (succ y))
def B12 : Formula := .implies (.not (.eq x .zero))
    (.someLE x (.eq (succ (.var 0)) (.var 1)))

def axioms : List Formula := [B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12]

theorem number_axioms_standard (p : Formula) (h : p ∈ axioms) :
    UniversalTruth stdModel p := by
  simp only [axioms,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    intro n s <;>
    simp [B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,x,y,succ,lt,iffF,
      Eval,evalTerm,stdModel,push,Nat.mul_add]
  all_goals first | omega | (intro hn; exact ⟨(show Nat from n 0) - 1, Nat.sub_le _ _, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)⟩)

theorem universal_ambient (p : Formula) (h : UniversalTruth stdModel p) :
    UniversalTruth ambient p := by
  classical
  intro n s
  have hs : ∀ y : S, ∃ f : Nat → List Bool, ofStrings f = y := fun y => Quotient.exists_rep y
  let nr : NR := fun j => Classical.choose (exists_seq (n j))
  let sr : SR := fun j => Classical.choose (hs (s j))
  have hn : Nrep nr = n := funext fun j => Classical.choose_spec (exists_seq (n j))
  have hsr : Srep sr = s := funext fun j => Classical.choose_spec (hs (s j))
  rw [← hn,← hsr,bounded_los]
  exact Filter.Eventually.of_forall fun i => h (natAt nr i) (strAt sr i)

theorem number_axioms_cut (p : Formula) (h : p ∈ axioms) :
    UniversalTruth canonicalCut p :=
  universal_descent canonicalInclusion p (universal_ambient p (number_axioms_standard p h))

/-- Literal L1 and L2 with henceforth canonical strings. -/
def L1 : Formula := .implies (.bit x 0) (lt x (.length 0))
def L2 : Formula := .implies (.eq (succ x) (.length 0)) (.bit x 0)
/-- Literal SE: equality of lengths and all in-range bits implies equality of strings. -/
def SE : Formula := .implies (.and (.eq (.length 0) (.length 1))
    (.allLE (.length 0) (.implies (lt (.var 0) (.length 0)) (iffF (.bit (.var 0) 0) (.bit (.var 0) 1)))))
    (.strEq 0 1)

theorem L1_cut : UniversalTruth canonicalCut L1 := by
  intro n s
  exact cut_bit_bound (n 0) (s 0)

theorem L2_cut : UniversalTruth canonicalCut L2 := by
  intro n s h
  change canonicalCut.add (n 0) canonicalCut.one = canonicalCut.length (s 0) at h
  have hn : canonicalCut.length (s 0) ≠ canonicalCut.zero := by
    intro hz
    have hx := number_axioms_cut B1 (by simp [axioms]) n s
    exact hx (h.trans hz)
  obtain ⟨a,ha,hb⟩ := cut_last_bit (s 0) hn
  let n' : NEnv canonicalCut := fun j => if j = 0 then n 0 else a
  have h2 := number_axioms_cut B2 (by simp [axioms]) n' s
  change canonicalCut.add (n' 0) canonicalCut.one = canonicalCut.add (n' 1) canonicalCut.one →
    n' 0 = n' 1 at h2
  have he : n 0 = a := by
    apply h2
    simp [n',h.trans ha.symm]
  change canonicalCut.bit (n 0) (s 0)
  rwa [he]

theorem SE_cut : UniversalTruth canonicalCut SE := by
  intro n s h
  change (canonicalCut.length (s 0) = canonicalCut.length (s 1) ∧
    ∀ a : canonicalCut.Num, canonicalCut.le a (canonicalCut.length (s 0)) →
      (canonicalCut.le a (canonicalCut.length (s 0)) ∧ a ≠ canonicalCut.length (s 0)) →
      ((canonicalCut.bit a (s 0) → canonicalCut.bit a (s 1)) ∧
        (canonicalCut.bit a (s 1) → canonicalCut.bit a (s 0)))) at h
  change s 0 = s 1
  apply cut_extensionality
  intro a
  constructor
  · intro ha
    have hb := cut_bit_bound a (s 0) ha
    exact (h.2 a hb.1 hb).1 ha
  · intro hb
    have ha := cut_bit_bound a (s 1) hb
    rw [← h.1] at ha
    exact (h.2 a ha.1 ha).2 hb

/-- All fifteen exact 2-BASIC matrices, including the quantified B12 and SE. -/
def allAxioms : List Formula := axioms ++ [L1,L2,SE]

theorem basic_cut (p : Formula) (h : p ∈ allAxioms) :
    UniversalTruth canonicalCut p := by
  simp only [allAxioms, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with ha | rfl | rfl | rfl
  · exact number_axioms_cut p ha
  · exact L1_cut
  · exact L2_cut
  · exact SE_cut

#print axioms basic_cut
end Basic

/-- Semantic satisfaction for the exact Cook--Nguyen base axiom list and
entire comprehension schema in our literal bounded-number grammar.
The newly existential string is not among the supplied parameter valuations. -/
def V0Semantic (A : ATG.TwoSorted.Model) : Prop :=
  (∀ p, p ∈ Basic.allAxioms → ATG.TwoSorted.UniversalTruth A p) ∧
  (∀ (p : ATG.TwoSorted.Formula) (n : ATG.TwoSorted.NEnv A) (s : ATG.TwoSorted.SEnv A)
    (b : A.Num), ∃ t : A.Str, A.le (A.length t) b ∧ ∀ x : A.Num,
      (A.le x b ∧ x ≠ b) → (A.bit x t ↔ ATG.TwoSorted.Eval A (ATG.TwoSorted.push x n) s p))

theorem canonicalCut_V0_semantic : V0Semantic canonicalCut := by
  refine ⟨Basic.basic_cut,?_⟩
  intro p n s b
  obtain ⟨t,ht,h⟩ := canonical_comprehension p n s b
  refine ⟨t,ht,?_⟩
  intro x hx
  exact (h x).trans ⟨fun hr => hr.2, fun hr => ⟨hx,hr⟩⟩

theorem replicate_true_canon (n : Nat) : Canon (List.replicate n true) := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    right
    simp [List.getLast?_replicate]

theorem retained_canon : CanonS retained :=
  (canonS_rep _).mpr (Filter.Eventually.of_forall fun i => replicate_true_canon i)

theorem omitted_canon : CanonS omitted :=
  (canonS_rep _).mpr (Filter.Eventually.of_forall fun _ => replicate_true_canon _)

/-- Nonstandard canonical string retained in the cut with length unequal to
every embedded standard numeral, and another canonical string omitted. -/
theorem nonstandard_canonical_cut :
    (∃ t : canonicalCut.Str, ∀ k : Nat, Len t.val ≠ standard k) ∧
      (∃ s : S, CanonS s ∧ ¬ Poly (Len s)) := by
  exact ⟨⟨⟨retained,retained_canon,retained_in_cut⟩,
    fun k => retained_length ▸ infinite_not_standard k⟩,
    ⟨omitted,omitted_canon,omitted_not_in_cut⟩⟩

#print axioms canonicalCut_V0_semantic
#print axioms nonstandard_canonical_cut
#print axioms canonical_comprehension
#print axioms cut_last_bit
#print axioms cut_extensionality
#print axioms trim_bit
#print axioms canon_ext
#print axioms trimS_length
#print axioms trimS_bit
end
end ATG.CanonicalStrings
