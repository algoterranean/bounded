import EncodingCount

namespace ATG.BooleanDerivative
open ATG.EncodingCount

variable {A : Type} [DecidableEq A]

/-- A support-list evaluator. For a genuine Boolean function the lists
represent their membership masks; no invariance is needed to extract
the derivative witness itself. -/
def derivative (f : List A→Bool) : List A→List A→Bool
  | [], z => f z
  | i::rest, z => derivative f rest z ^^ derivative f rest (i::z)

/-- If every support list of length ≤r has zero value, every iterated
derivative of combined direction/base length ≤r is zero. -/
theorem low_vanish (f : List A→Bool) (r : Nat)
    (low : ∀ z, z.length≤r → f z=false)
    (I z : List A) (h : I.length+z.length≤r) :
    derivative f I z=false := by
  induction I generalizing z with
  | nil =>
    exact low z (by simpa using h)
  | cons i rest ih =>
    have h1 := ih z (by simp at h; omega)
    have h2 := ih (i::z) (by simp at h ⊢; omega)
    simp [derivative,h1,h2]

/-- Follow the suffix chain from [] to y, adding one genuine support
coordinate at each step. There is an adjacent 0→1 change. The chosen
new support is a sublist of the original witness. -/
theorem adjacent_change (g : List A→Bool) (y : List A)
    (zero : g []=false) (one : g y=true) :
    ∃ i z, (i::z).Sublist y ∧ g z=false ∧ g (i::z)=true := by
  induction y with
  | nil => rw [zero] at one; contradiction
  | cons i tail ih =>
    cases h : g tail
    · exact ⟨i,tail,List.Sublist.refl _,h,one⟩
    · obtain ⟨a,z,hs,h0,h1⟩ := ih h
      exact ⟨a,z,List.Sublist.cons _ hs,h0,h1⟩

/-- Direction/base support disjointness. -/
def disjoint (I z : List A) : Prop :=
  ∀ a, a∈I → a∉z

/-- One actual extraction step: append a new distinct direction
from the old witness and retain a shorter disjoint base support. -/
theorem derivative_step (f : List A→Bool) (r : Nat)
    (low : ∀ z, z.length≤r → f z=false)
    (I y : List A) (hI : I.length≤r)
    (ndI : I.Nodup) (ndY : y.Nodup) (dj : disjoint I y)
    (one : derivative f I y=true) :
    ∃ i z, (i::I).Nodup ∧ z.Nodup ∧ disjoint (i::I) z ∧
      (i::z).Sublist y ∧ derivative f (i::I) z=true := by
  have h0 := low_vanish f r low I [] (by simpa using hI)
  obtain ⟨i,z,hs,hz,hiz⟩ := adjacent_change (derivative f I) y h0 one
  have hnd := ndY.sublist hs
  obtain ⟨hinz,ndz⟩ := List.nodup_cons.mp hnd
  have hiy : i∈y := hs.subset (by simp)
  have hinI : i∉I := fun h => dj i h hiy
  refine ⟨i,z,List.nodup_cons.mpr ⟨hinI,ndI⟩,ndz,?_,hs,?_⟩
  · intro a ha hz'
    rcases List.mem_cons.mp ha with he|he
    · exact hinz (he ▸ hz')
    · exact dj a he (hs.subset (List.mem_cons_of_mem i hz'))
  · simp [derivative,hz,hiz]

/-- Perform exactly the remaining number of derivative extensions.
The premises are checked local low-weight evaluations and explicit
support/witness invariants, not an assumed degree obstruction. -/
theorem extend_to_order (f : List A→Bool) (r remaining : Nat)
    (low : ∀ z, z.length≤r → f z=false)
    (I y : List A) (size : I.length+remaining=r+1)
    (ndI : I.Nodup) (ndY : y.Nodup) (dj : disjoint I y)
    (one : derivative f I y=true) :
    ∃ K z, K.length=r+1 ∧ K.Nodup ∧ z.Nodup ∧
      disjoint K z ∧ derivative f K z=true := by
  induction remaining generalizing I y with
  | zero =>
    exact ⟨I,y,by omega,ndI,ndY,dj,one⟩
  | succ remaining ih =>
    have hI : I.length≤r := by omega
    obtain ⟨i,z,hK,hz,hdj,_,hw⟩ :=
      derivative_step f r low I y hI ndI ndY dj one
    apply ih (i::I) z _ hK hz hdj hw
    simp only [List.length_cons]
    omega

/-- PI198 high-order witness from a single positive point after all
low-weight evaluations vanish. The produced directions are distinct
and outside its remaining base support. -/
theorem high_derivative_exists (f : List A→Bool) (r : Nat)
    (low : ∀ z, z.length≤r → f z=false)
    (y : List A) (nd : y.Nodup) (one : f y=true) :
    ∃ K z, K.length=r+1 ∧ K.Nodup ∧ z.Nodup ∧
      disjoint K z ∧ derivative f K z=true := by
  exact extend_to_order f r (r+1) low [] y (by simp) (by simp) nd
    (by simp [disjoint]) one

/-- Actual evaluation tree leaves of an order-I derivative. -/
def evalLeaves : List A→List A→List (List A)
  | [], z => [z]
  | i::rest, z => evalLeaves rest z ++ evalLeaves rest (i::z)

def xorFold : List Bool→Bool
  | [] => false
  | b::bs => b ^^ xorFold bs

theorem xorFold_append (a b : List Bool) :
    xorFold (a++b)=(xorFold a ^^ xorFold b) := by
  induction a with
  | nil => simp [xorFold]
  | cons x xs ih => simp only [List.cons_append,xorFold,ih,Bool.xor_assoc]

/-- Exactly 2^|I| explicit verifier evaluations in the final witness. -/
theorem leaf_count (I z : List A) : (evalLeaves I z).length=2^I.length := by
  induction I generalizing z with
  | nil => rfl
  | cons i rest ih =>
    simp only [evalLeaves,List.length_append,List.length_cons,ih,Nat.pow_succ]
    omega

theorem leaf_eval (f : List A→Bool) (I z : List A) :
    derivative f I z=xorFold ((evalLeaves I z).map f) := by
  induction I generalizing z with
  | nil => simp [derivative,evalLeaves,xorFold]
  | cons i rest ih => simp [derivative,evalLeaves,List.map_append,xorFold_append,← ih]

/-- A squarefree Boolean monomial on support masks (the proof below
also permits repeated variables in the monomial list). -/
def monomial (term z : List A) : Bool :=
  term.all (fun a => decide (a∈z))

/-- Agreement on all monomial variables suffices for equal value. -/
theorem monomial_dep (term x y : List A)
    (agree : ∀ a, a∈term → (a∈x ↔ a∈y)) :
    monomial term x=monomial term y := by
  induction term with
  | nil => rfl
  | cons a term ih =>
    have h := agree a (by simp)
    have htail := ih (fun b hb => agree b (List.mem_cons_of_mem a hb))
    simp only [monomial,List.all_cons] at *
    by_cases hx : a∈x
    · have hy := h.mp hx
      simp [hx,hy,htail]
    · have hy : a∉y := fun hy => hx (h.mpr hy)
      simp [hx,hy]

/-- Iterating differences never adds dependence on variables absent
from the original monomial. -/
theorem derivative_dep (term I x y : List A)
    (agree : ∀ a, a∈term → (a∈x ↔ a∈y)) :
    derivative (monomial term) I x=derivative (monomial term) I y := by
  induction I generalizing x y with
  | nil => exact monomial_dep term x y agree
  | cons i rest ih =>
    have h1 := ih x y agree
    have h2 := ih (i::x) (i::y) (fun a ha => by
      simp only [List.mem_cons]
      exact or_congr Iff.rfl (agree a ha))
    simp [derivative,h1,h2]

/-- Any derivative along a variable not in the monomial annihilates it.
This remains true after any other distinct or repeated difference. -/
theorem absent_annihilates (term I z : List A) (i : A)
    (hi : i∈I) (hn : i∉term) :
    derivative (monomial term) I z=false := by
  induction I generalizing z with
  | nil => simp at hi
  | cons a rest ih =>
    rcases List.mem_cons.mp hi with he|he
    · subst a
      have hagree : ∀ a, a∈term → (a∈z ↔ a∈i::z) := by
        intro a ha
        have hne : a≠i := by intro he; exact hn (he ▸ ha)
        simp [hne]
      have h := derivative_dep term rest z (i::z) hagree
      simp [derivative,h]
    · simp [derivative,ih z he,ih (a::z) he]

theorem xor_interchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Linearity of actual recursive derivatives in the Boolean evaluator. -/
theorem derivative_linear (f g : List A→Bool) (I z : List A) :
    derivative (fun x => f x ^^ g x) I z =
      (derivative f I z ^^ derivative g I z) := by
  induction I generalizing z with
  | nil => rfl
  | cons i rest ih =>
    simp only [derivative,ih]
    exact xor_interchange _ _ _ _

def polynomial : List (List A)→List A→Bool
  | [], _ => false
  | term::rest, z => monomial term z ^^ polynomial rest z

theorem constant_zero_derivative (I z : List A) :
    derivative (fun _ => false) I z=false := by
  induction I generalizing z with
  | nil => rfl
  | cons i rest ih => simp [derivative,ih]

/-- Every polynomial represented as an XOR of monomials of length ≤r
is annihilated by more than r distinct derivatives. The missing
variable exists by exact finite list pigeonhole, not a degree axiom. -/
theorem degree_bound_annihilates (terms : List (List A)) (r : Nat)
    (bound : ∀ term, term∈terms → term.length≤r)
    (I z : List A) (nd : I.Nodup) (size : r<I.length) :
    derivative (polynomial terms) I z=false := by
  induction terms with
  | nil => exact constant_zero_derivative I z
  | cons term rest ih =>
    have ht := bound term (by simp)
    have hmissing : ∃ i, i∈I ∧ i∉term := by
      by_cases h : ∀ i, i∈I → i∈term
      · have hle := length_le_subset I term nd h
        omega
      · exact Classical.not_not.mp (fun hn => h (fun i hi => by
          by_cases he : i∈term
          · exact he
          · exact False.elim (hn ⟨i,hi,he⟩)))
    obtain ⟨i,hi,hn⟩ := hmissing
    have hm := absent_annihilates term I z i hi hn
    have hr := ih (fun a ha => bound a (List.mem_cons_of_mem term ha))
    change derivative (fun x => monomial term x ^^ polynomial rest x) I z=false
    rw [derivative_linear,hm,hr]
    rfl

/-- The extracted witness cannot have any low-degree polynomial
representation on the support masks. -/
theorem low_pool_escape (f : List A→Bool) (r : Nat)
    (low : ∀ z, z.length≤r → f z=false)
    (y : List A) (nd : y.Nodup) (one : f y=true) :
    ¬∃ terms : List (List A),
      (∀ term, term∈terms → term.length≤r) ∧ (∀ z, f z=polynomial terms z) := by
  rintro ⟨terms,hdegree,heq⟩
  obtain ⟨I,z,hlen,hnd,_,_,hw⟩ := high_derivative_exists f r low y nd one
  have hf : f=polynomial terms := funext heq
  rw [hf,degree_bound_annihilates terms r hdegree I z hnd (by omega)] at hw
  contradiction

/-- A support-list normalization, retaining precisely the membership
mask and never increasing its length. -/
def normalize : List A→List A
  | [] => []
  | a::xs =>
    let rest := normalize xs
    if a∈rest then rest else a::rest

theorem normalize_spec (xs : List A) :
    (normalize xs).Nodup ∧ (normalize xs).length≤xs.length ∧
      ∀ a, a∈normalize xs ↔ a∈xs := by
  induction xs with
  | nil => simp [normalize]
  | cons a xs ih =>
    obtain ⟨hnd,hlen,hm⟩ := ih
    by_cases h : a∈normalize xs
    · simp only [normalize,h,if_pos]
      refine ⟨hnd,by simp; omega,?_⟩
      intro x
      constructor
      · intro hx; exact List.mem_cons_of_mem a ((hm x).mp hx)
      · intro hx
        rcases List.mem_cons.mp hx with he|he
        · exact he.symm ▸ h
        · exact (hm x).mpr he
    · rw [normalize, if_neg h]
      refine ⟨List.nodup_cons.mpr ⟨h,hnd⟩,by simp; omega,?_⟩
      intro x
      simp only [List.mem_cons,hm]

/-- Interpret each list as a genuine Boolean membership vector. -/
def maskEval (f : (A→Bool)→Bool) (xs : List A) : Bool :=
  f (fun a => decide (a∈xs))

theorem mask_normalize (f : (A→Bool)→Bool) (xs : List A) :
    maskEval f (normalize xs)=maskEval f xs := by
  unfold maskEval
  congr 1
  funext a
  have hm := (normalize_spec xs).2.2 a
  by_cases hx : a∈xs
  · simp [hx,hm.mpr hx]
  · have hn : a∉normalize xs := fun h => hx (hm.mp h)
    simp [hx,hn]

/-- The actual PI198 low-pool premise checks only distinct support
lists of size at most r; the mask adapter proves the stronger
list-evaluator premise automatically by normalization. -/
theorem mask_low_pool_high_derivative (f : (A→Bool)→Bool) (r : Nat)
    (low : ∀ z : List A, z.Nodup → z.length≤r → maskEval f z=false)
    (y : List A) (nd : y.Nodup) (one : maskEval f y=true) :
    ∃ K z, K.length=r+1 ∧ K.Nodup ∧ z.Nodup ∧
      disjoint K z ∧ xorFold ((evalLeaves K z).map (maskEval f))=true ∧
      (evalLeaves K z).length=2^(r+1) := by
  have hl : ∀ z, z.length≤r → maskEval f z=false := by
    intro z hz
    obtain ⟨hnd,hlen,_⟩ := normalize_spec z
    have h := low (normalize z) hnd (by omega)
    simpa only [mask_normalize] using h
  obtain ⟨K,z,hlen,hnd,hndz,hdj,hw⟩ :=
    high_derivative_exists (maskEval f) r hl y nd one
  refine ⟨K,z,hlen,hnd,hndz,hdj,?_,?_⟩
  · rw [← leaf_eval]
    exact hw
  · rw [leaf_count,hlen]

end ATG.BooleanDerivative
#print axioms ATG.BooleanDerivative.mask_low_pool_high_derivative
#print axioms ATG.BooleanDerivative.high_derivative_exists
#print axioms ATG.BooleanDerivative.leaf_eval
#print axioms ATG.BooleanDerivative.low_pool_escape
