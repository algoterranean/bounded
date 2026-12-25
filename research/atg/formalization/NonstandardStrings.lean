import NonstandardArithmetic
import TwoSortedSemantics

/-! Actual string quotient over finite Boolean lists and polynomial-value
number cut, as a concrete instantiation of bounded-number absoluteness.
This is not yet a V0 model (bounded comprehension remains to prove). -/
namespace ATG.NonstandardStrings
open ATG.NonstandardArithmetic
open Filter
noncomputable section

def S := (U : Filter ℕ).Product (fun _ : ℕ => List Bool)

def ofStrings (f : ℕ → List Bool) : S :=
  (f : (U : Filter ℕ).Product (fun _ : ℕ => List Bool))

def Len (s : S) : M :=
  Quotient.liftOn s (fun f => ofSeq (fun i => (f i).length))
    (by
      intro f g h
      apply Quotient.sound
      exact h.mono fun i hi => congrArg List.length hi)

def rawBit (n : ℕ) (s : List Bool) : Prop :=
  (s[n]?).getD false = true

def Bit (a : M) (s : S) : Prop :=
  Quotient.liftOn₂ a s (fun f g => ∀ᶠ i in (U : Filter ℕ), rawBit (f i) (g i))
    (by
      intro f g f' g' hf hg
      apply propext
      constructor
      · intro h
        exact (h.and (hf.and hg)).mono fun i hi => by rw [← hi.2.1, ← hi.2.2]; exact hi.1
      · intro h
        exact (h.and (hf.and hg)).mono fun i hi => by rw [hi.2.1, hi.2.2]; exact hi.1)

def ambient : ATG.TwoSorted.Model where
  Num := M
  Str := S
  zero := standard 0
  one := standard 1
  add := addM
  mul := mulM
  length := Len
  le := leM
  bit := Bit

/-- Standard finite-string number model. -/
def stdModel : ATG.TwoSorted.Model where
  Num := ℕ
  Str := List Bool
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  length := List.length
  le := Nat.le
  bit := rawBit

abbrev NR := Nat → Nat → Nat
abbrev SR := Nat → Nat → List Bool

def Nrep (n : NR) : ATG.TwoSorted.NEnv ambient := fun j => ofSeq (n j)
def Srep (s : SR) : ATG.TwoSorted.SEnv ambient := fun j => ofStrings (s j)
def natAt (n : NR) (i : Nat) : ATG.TwoSorted.NEnv stdModel := fun j => n j i
def strAt (s : SR) (i : Nat) : ATG.TwoSorted.SEnv stdModel := fun j => s j i

theorem eval_term_seq (t : ATG.TwoSorted.NTerm) (n : NR) (s : SR) :
    ATG.TwoSorted.evalTerm ambient (Nrep n) (Srep s) t =
      ofSeq (fun i => ATG.TwoSorted.evalTerm stdModel (natAt n i) (strAt s i) t) := by
  induction t with
  | var => rfl
  | zero => rfl
  | one => rfl
  | add a b ha hb =>
    change addM _ _ = _
    rw [ha,hb,addM_seq]
    rfl
  | mul a b ha hb =>
    change mulM _ _ = _
    rw [ha,hb,mulM_seq]
    rfl
  | length => rfl

theorem push_rep (f : Nat → Nat) (n : NR) :
    ATG.TwoSorted.push (ofSeq f) (Nrep n) = Nrep (ATG.TwoSorted.push f n) := by
  funext j
  cases j <;> rfl

theorem push_at (f : Nat → Nat) (n : NR) (i : Nat) :
    natAt (ATG.TwoSorted.push f n) i = ATG.TwoSorted.push (f i) (natAt n i) := by
  funext j
  cases j <;> rfl

theorem seq_eq (f g : Nat → Nat) :
    ofSeq f = ofSeq g ↔ ∀ᶠ i in (U : Filter Nat), f i = g i :=
  ⟨Quotient.exact,fun h => Quotient.sound h⟩

theorem str_seq_eq (f g : Nat → List Bool) :
    ofStrings f = ofStrings g ↔ ∀ᶠ i in (U : Filter Nat), f i = g i :=
  ⟨Quotient.exact,fun h => Quotient.sound h⟩

/-- Selection for ambient existential witnesses. -/
theorem eventually_exists_choice (R : Nat → Nat → Prop) :
    (∀ᶠ i in (U : Filter Nat), ∃ x, R i x) ↔
      ∃ f : Nat → Nat, ∀ᶠ i in (U : Filter Nat), R i (f i) := by
  classical
  constructor
  · intro h
    exact ⟨fun i => if h' : ∃ x, R i x then Classical.choose h' else 0,
      h.mono fun i hi => by simp only [dif_pos hi]; exact Classical.choose_spec hi⟩
  · rintro ⟨f,h⟩
    exact h.mono fun i hi => ⟨f i,hi⟩

theorem eventually_forall_choice (R : Nat → Nat → Prop) :
    (∀ᶠ i in (U : Filter Nat), ∀ x, R i x) ↔
      ∀ f : Nat → Nat, ∀ᶠ i in (U : Filter Nat), R i (f i) := by
  classical
  constructor
  · intro h f
    exact h.mono fun i hi => hi (f i)
  · intro h
    by_contra hn
    have hn' : ∀ᶠ i in (U : Filter Nat), ∃ x, ¬ R i x := by
      simpa only [not_forall] using
        ((Ultrafilter.eventually_not (f := U)).mpr hn)
    obtain ⟨f,hf⟩ := (eventually_exists_choice fun i x => ¬R i x).mp hn'
    exact (Ultrafilter.eventually_not (f := U)).mp hf (h f)

/-- Łoś-style coordinate evaluation theorem for the actual shared two-sorted
bounded grammar, with string parameters and number quantifiers. -/
theorem bounded_los (p : ATG.TwoSorted.Formula) :
    ∀ (n : NR) (s : SR), ATG.TwoSorted.Eval ambient (Nrep n) (Srep s) p ↔
      ∀ᶠ i in (U : Filter ℕ), ATG.TwoSorted.Eval stdModel (natAt n i) (strAt s i) p := by
  induction p with
  | falsum => intro n s; exact Filter.eventually_const.symm
  | truth => intro n s; exact Filter.eventually_const.symm
  | eq a b =>
      intro n s
      simp only [ATG.TwoSorted.Eval, eval_term_seq]
      exact seq_eq _ _
  | strEq i j =>
      intro n s
      exact str_seq_eq _ _
  | le a b =>
      intro n s
      simp only [ATG.TwoSorted.Eval, eval_term_seq]
      exact leM_seq _ _
  | bit a j =>
      intro n s
      simp only [ATG.TwoSorted.Eval, eval_term_seq]
      rfl
  | not p hp =>
      intro n s
      simp only [ATG.TwoSorted.Eval,hp n s,Ultrafilter.eventually_not]
  | and p q hp hq =>
      intro n s
      simp only [ATG.TwoSorted.Eval,Filter.eventually_and]
      exact and_congr (hp n s) (hq n s)
  | or p q hp hq =>
      intro n s
      simp only [ATG.TwoSorted.Eval,Ultrafilter.eventually_or]
      exact or_congr (hp n s) (hq n s)
  | implies p q hp hq =>
      intro n s
      simp only [ATG.TwoSorted.Eval,Ultrafilter.eventually_imp]
      exact imp_congr (hp n s) (hq n s)
  | allLE t p hp =>
      intro n s
      simp only [ATG.TwoSorted.Eval,eval_term_seq]
      change (∀ x : M, leM x (ofSeq fun i => ATG.TwoSorted.evalTerm stdModel (natAt n i) (strAt s i) t) → ATG.TwoSorted.Eval ambient (ATG.TwoSorted.push x (Nrep n)) (Srep s) p) ↔
        ∀ᶠ i in (U : Filter Nat), ∀ x : Nat, x ≤ ATG.TwoSorted.evalTerm stdModel (natAt n i) (strAt s i) t → ATG.TwoSorted.Eval stdModel (ATG.TwoSorted.push x (natAt n i)) (strAt s i) p
      rw [eventually_forall_choice]
      constructor
      · intro h f
        rw [Ultrafilter.eventually_imp, ← leM_seq]
        intro hf
        have h' := h (ofSeq f) hf
        rw [push_rep] at h'
        have h'' := (hp (ATG.TwoSorted.push f n) s).mp h'
        simpa only [push_at] using h''
      · intro h x hx
        obtain ⟨f,rfl⟩ := exists_seq x
        rw [push_rep]
        apply (hp (ATG.TwoSorted.push f n) s).mpr
        have hf := h f
        rw [Ultrafilter.eventually_imp] at hf
        simpa only [push_at] using hf ((leM_seq _ _).mp hx)
  | someLE t p hp =>
      intro n s
      simp only [ATG.TwoSorted.Eval,eval_term_seq]
      change (∃ x : M, leM x (ofSeq fun i => ATG.TwoSorted.evalTerm stdModel (natAt n i) (strAt s i) t) ∧ ATG.TwoSorted.Eval ambient (ATG.TwoSorted.push x (Nrep n)) (Srep s) p) ↔
        ∀ᶠ i in (U : Filter Nat), ∃ x : Nat, x ≤ ATG.TwoSorted.evalTerm stdModel (natAt n i) (strAt s i) t ∧ ATG.TwoSorted.Eval stdModel (ATG.TwoSorted.push x (natAt n i)) (strAt s i) p
      rw [eventually_exists_choice]
      constructor
      · rintro ⟨x,hx,hb⟩
        obtain ⟨f,rfl⟩ := exists_seq x
        rw [push_rep] at hb
        refine ⟨f, Filter.eventually_and.mpr ⟨(leM_seq _ _).mp hx, ?_⟩⟩
        simpa only [push_at] using (hp (ATG.TwoSorted.push f n) s).mp hb
      · rintro ⟨f,hf⟩
        have h := Filter.eventually_and.mp hf
        refine ⟨ofSeq f, (leM_seq _ _).mpr h.1, ?_⟩
        rw [push_rep]
        apply (hp (ATG.TwoSorted.push f n) s).mpr
        simpa only [push_at] using h.2

/-- Exact raw finite-list comprehension at each index. -/
def compSeq (p : ATG.TwoSorted.Formula) (n : NR) (s : SR) (b : Nat → Nat)
    (i : Nat) : List Bool := by
  classical
  exact List.ofFn (fun x : Fin (b i) =>
    if ATG.TwoSorted.Eval stdModel (ATG.TwoSorted.push x.val (natAt n i)) (strAt s i) p
    then true else false)

theorem compSeq_length (p : ATG.TwoSorted.Formula) (n : NR) (s : SR) (b : Nat → Nat) (i : Nat) :
    (compSeq p n s b i).length = b i := by
  simp [compSeq]

theorem compSeq_bit (p : ATG.TwoSorted.Formula) (n : NR) (s : SR) (b : Nat → Nat) (i x : Nat) :
    rawBit x (compSeq p n s b i) ↔
      x < b i ∧ ATG.TwoSorted.Eval stdModel (ATG.TwoSorted.push x (natAt n i)) (strAt s i) p := by
  classical
  unfold rawBit compSeq
  rw [List.getElem?_ofFn]
  by_cases h : x < b i
  · simp [h]
  · simp [h]

def ltM (a b : M) : Prop := leM a b ∧ a ≠ b

theorem ltM_seq (f g : Nat → Nat) :
    ltM (ofSeq f) (ofSeq g) ↔ ∀ᶠ i in (U : Filter Nat), f i < g i := by
  unfold ltM
  rw [leM_seq]
  change ((∀ᶠ i in (U : Filter Nat), f i ≤ g i) ∧ ¬ ofSeq f = ofSeq g) ↔ _
  rw [seq_eq, ← Ultrafilter.eventually_not, ← Filter.eventually_and]
  constructor
  · intro h; exact h.mono fun i hi => Nat.lt_iff_le_and_ne.mpr hi
  · intro h; exact h.mono fun i hi => Nat.lt_iff_le_and_ne.mp hi

theorem ambient_comprehension_rep (p : ATG.TwoSorted.Formula)
    (n : NR) (s : SR) (b : Nat → Nat) :
    ∃ t : S, Len t = ofSeq b ∧ ∀ x : M,
      Bit x t ↔ ltM x (ofSeq b) ∧
        ATG.TwoSorted.Eval ambient (ATG.TwoSorted.push x (Nrep n)) (Srep s) p := by
  refine ⟨ofStrings (compSeq p n s b), ?_, ?_⟩
  · change ofSeq (fun i => (compSeq p n s b i).length) = ofSeq b
    congr
    funext i
    exact compSeq_length p n s b i
  · intro x
    obtain ⟨f,rfl⟩ := exists_seq x
    change (∀ᶠ i in (U : Filter Nat), rawBit (f i) (compSeq p n s b i)) ↔ _
    rw [push_rep,bounded_los]
    simp only [compSeq_bit,Filter.eventually_and,ltM_seq,push_at]

theorem ambient_comprehension (p : ATG.TwoSorted.Formula)
    (n : ATG.TwoSorted.NEnv ambient) (s : ATG.TwoSorted.SEnv ambient) (b : M) :
    ∃ t : S, Len t = b ∧ ∀ x : M, Bit x t ↔
      ltM x b ∧ ATG.TwoSorted.Eval ambient (ATG.TwoSorted.push x n) s p := by
  classical
  have hs : ∀ y : S, ∃ f : Nat → List Bool, ofStrings f = y :=
    fun y => Quotient.exists_rep y
  let nr : NR := fun j => Classical.choose (exists_seq (n j))
  let sr : SR := fun j => Classical.choose (hs (s j))
  have hn : Nrep nr = n := funext fun j => Classical.choose_spec (exists_seq (n j))
  have hsr : Srep sr = s := funext fun j => Classical.choose_spec (hs (s j))
  obtain ⟨br,rfl⟩ := exists_seq b
  simpa only [hn,hsr] using ambient_comprehension_rep p nr sr br

/-- Actual string part of this cut: only strings whose actual length is a
number in the polynomial value cut. -/
def CutStr := { s : S // Poly (Len s) }

def cut : ATG.TwoSorted.Model where
  Num := {a : M // Poly a}
  Str := CutStr
  zero := ⟨standard 0,std_poly 0⟩
  one := ⟨standard 1,std_poly 1⟩
  add := fun a b => ⟨addM a.val b.val,poly_add a.property b.property⟩
  mul := fun a b => ⟨mulM a.val b.val,poly_mul a.property b.property⟩
  length := fun s => ⟨Len s.val,s.property⟩
  le := fun a b => leM a.val b.val
  bit := fun a s => Bit a.val s.val

def inclusion : ATG.TwoSorted.InitialEmbedding cut ambient where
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

theorem cut_absoluteness (p : ATG.TwoSorted.Formula)
    (n : ATG.TwoSorted.NEnv cut) (s : ATG.TwoSorted.SEnv cut) :
    ATG.TwoSorted.Eval cut n s p ↔
      ATG.TwoSorted.Eval ambient (inclusion.nImage n) (inclusion.sImage s) p :=
  inclusion.bounded_absoluteness p n s

theorem cut_universal_descent (p : ATG.TwoSorted.Formula)
    (h : ATG.TwoSorted.UniversalTruth ambient p) :
    ATG.TwoSorted.UniversalTruth cut p :=
  ATG.TwoSorted.universal_descent inclusion p h

/-- Genuine bounded comprehension of the raw finite-word semantics in the
cut. The chosen witness has exact length b (thus it belongs to CutStr).
This is stronger than length≤b for raw words but not canonical V0 strings. -/
theorem cut_comprehension (p : ATG.TwoSorted.Formula)
    (n : ATG.TwoSorted.NEnv cut) (s : ATG.TwoSorted.SEnv cut) (b : cut.Num) :
    ∃ t : cut.Str, cut.length t = b ∧ ∀ x : cut.Num,
      cut.bit x t ↔ (cut.le x b ∧ x ≠ b) ∧
        ATG.TwoSorted.Eval cut (ATG.TwoSorted.push x n) s p := by
  obtain ⟨t,ht,hb⟩ := ambient_comprehension p (inclusion.nImage n) (inclusion.sImage s) b.val
  have hp : Poly (Len t) := ht.symm ▸ b.property
  refine ⟨⟨t,hp⟩,Subtype.ext ht,?_⟩
  intro x
  change Bit x.val t ↔ (leM x.val b.val ∧ x ≠ b) ∧ _
  rw [hb x.val]
  have he := (cut_absoluteness p (ATG.TwoSorted.push x n) s).symm
  rw [inclusion.push_image] at he
  change (ATG.TwoSorted.Eval ambient (ATG.TwoSorted.push x.val (inclusion.nImage n)) (inclusion.sImage s) p ↔ _) at he
  unfold ltM
  exact and_congr (and_congr Iff.rfl (not_congr ⟨Subtype.ext,congrArg Subtype.val⟩)) he

/-- Explicit strings of variable lengths, some retained and some omitted. -/
def retained : S := ofStrings (fun i => List.replicate i true)
def omitted : S := ofStrings (fun i => List.replicate ((i+2)^(i+2)) true)

theorem retained_length : Len retained = infinite := by
  change ofSeq (fun i => (List.replicate i true).length) = ofSeq id
  congr
  funext i
  simp

theorem omitted_length : Len omitted = enormous := by
  change ofSeq (fun i => (List.replicate ((i+2)^(i+2)) true).length) = enormous
  congr
  funext i
  simp

theorem retained_in_cut : Poly (Len retained) :=
  retained_length.symm ▸ infinite_poly

theorem omitted_not_in_cut : ¬ Poly (Len omitted) :=
  fun h => enormous_not_poly (omitted_length ▸ h)

/-- Raw lists are not the canonical finite-set string presentation:
the empty word and one explicit zero have identical bits. -/
theorem raw_extensionality_counterexample :
    ([] : List Bool) ≠ [false] ∧
      ∀ i, rawBit i [] ↔ rawBit i [false] := by
  constructor
  · decide
  · intro i
    cases i <;> simp [rawBit]

#print axioms bounded_los
#print axioms ambient_comprehension
#print axioms cut_comprehension
#print axioms inclusion
#print axioms cut_absoluteness
#print axioms cut_universal_descent
#print axioms retained_in_cut
#print axioms omitted_not_in_cut
#print axioms raw_extensionality_counterexample
end
end ATG.NonstandardStrings
