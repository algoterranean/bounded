import BooleanCubeDistance

namespace ATG.PatternInterpolation
open ATG.BooleanCubeDistance

/-- Semantic zero has every degree cap in the explicit recursive
multilinear representation. Its two restrictions force both subtree
polynomials to be zero. -/
theorem zero_any_degree {n : Nat} (p : Poly n) (b : Nat)
    (hz : isZero p) : degreeLE p b := by
  induction p generalizing b with
  | constant => trivial
  | @split n p q ihp ihq =>
    have hp : isZero p := by
      intro z
      simpa [eval] using hz (false,z)
    have hq : isZero q := by
      intro z
      simpa [eval,hp z] using hz (true,z)
    cases b with
    | zero => exact ⟨ihp 0 hp,hq⟩
    | succ b => exact ⟨ihp (b+1) hp,ihq b hq⟩

/-- Monotonicity of the genuine multilinear degree cap. -/
theorem degree_mono {n : Nat} (p : Poly n) (a b : Nat)
    (h : a≤b) (degree : degreeLE p a) : degreeLE p b := by
  induction p generalizing a b with
  | constant => trivial
  | @split n p q ihp ihq =>
    cases a with
    | zero =>
      cases b with
      | zero => exact degree
      | succ b =>
        exact ⟨ihp 0 (b+1) (by omega) degree.1,zero_any_degree q b degree.2⟩
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        exact ⟨ihp (a+1) (b+1) h degree.1,ihq a b (by omega) degree.2⟩

/-- The actual constant polynomial on any cube dimension. -/
def constPoly : (n : Nat)→Bool→Poly n
  | 0, c => .constant c
  | n+1, c => .split (constPoly n c) (zeroPoly n)

theorem const_eval (n : Nat) (c : Bool) (x : Cube n) :
    eval (constPoly n c) x=c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [constPoly,eval,ih,zeroPoly_eval n x.2]

theorem const_degree (n b : Nat) (c : Bool) : degreeLE (constPoly n c) b := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih =>
    cases b with
    | zero => exact ⟨ih 0,zeroPoly_eval n⟩
    | succ b => exact ⟨ih (b+1),zeroPoly_degree n b⟩

/-- Project the actual list of supplied patterns into its two
coordinate fibers. Repetition of identical patterns is harmless;
no sampling probability or full cube coverage is assumed. -/
def fiber {n : Nat} (bit : Bool) (xs : List (Cube (n+1))) : List (Cube n) :=
  (xs.filter (fun x => x.1 == bit)).map Prod.snd

theorem fiber_contains {n : Nat} (bit : Bool) (xs : List (Cube (n+1)))
    (z : Cube n) (h : (bit,z)∈xs) : z∈fiber bit xs := by
  exact List.mem_map.mpr ⟨(bit,z),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

theorem fiber_length_partition {n : Nat} (xs : List (Cube (n+1))) :
    (fiber false xs).length+(fiber true xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨b,z⟩ := a
    cases b <;> simp [fiber,List.filter] at * <;> omega

/-- A finite distinct-pattern interpolation bound, in fact valid for
lists with duplicates as well: if fewer than 2^(b+1) patterns are
supplied, any actual function values on them have a degree-b
multilinear polynomial interpolation.

Proof is a recursive majority/minority fiber construction. Fit the
larger branch at degree b; correct the smaller branch with a single
new coordinate times a degree-(b-1) residual. This avoids assuming
a staircase basis or a linear-algebra dimension theorem. -/
theorem interpolate_small (n b : Nat) (xs : List (Cube n)) (f : Cube n→Bool)
    (small : xs.length<2^(b+1)) :
    ∃ p : Poly n, degreeLE p b ∧ ∀ x, x∈xs→eval p x=f x := by
  induction n generalizing b with
  | zero =>
    exact ⟨.constant (f ()),by trivial,fun x _ => by cases x; rfl⟩
  | succ n ih =>
    -- At degree zero there is at most one recorded pattern.
    cases b with
    | zero =>
      have hs : xs.length<2 := by simpa using small
      have hlen : xs.length≤1 := by omega
      cases xs with
      | nil => exact ⟨constPoly (n+1) false,const_degree _ _ _,by simp⟩
      | cons a rest =>
        have hrest : rest=[] := List.length_eq_zero_iff.mp (by
          simp only [List.length_cons] at hlen
          omega)
        subst rest
        refine ⟨constPoly (n+1) (f a),const_degree _ _ _,?_⟩
        intro x hx
        have he : x=a := by simpa using hx
        subst x
        exact const_eval _ _ _
    | succ b =>
      let left := fiber false xs
      let right := fiber true xs
      have hsize : left.length+right.length=xs.length :=
        fiber_length_partition xs
      have hpow : 2^(b+1+1)=2^(b+1)*2 := Nat.pow_succ _ _
      have hleft : left.length<2^(b+1+1) := by omega
      have hright : right.length<2^(b+1+1) := by omega
      by_cases hmajor : right.length≤left.length
      · -- Fit the false branch first; only the true branch needs correction.
        have hminor : right.length<2^(b+1) := by rw [hpow] at small; omega
        obtain ⟨p,hp,hpfit⟩ := ih (b+1) left (fun z => f (false,z)) hleft
        obtain ⟨q,hq,hqfit⟩ := ih b right
          (fun z => eval p z ^^ f (true,z)) hminor
        refine ⟨.split p q,⟨hp,hq⟩,?_⟩
        intro x hx
        obtain ⟨bit,z⟩ := x
        cases bit with
        | false =>
          have hz : z∈left := fiber_contains false xs z hx
          simp [eval,hpfit z hz]
        | true =>
          have hz : z∈right := fiber_contains true xs z hx
          simp [eval,hqfit z hz,xor_cancel]
      · -- Fit the true branch first; correct only the false branch.
        have hminor : left.length<2^(b+1) := by rw [hpow] at small; omega
        obtain ⟨p,hp,hpfit⟩ := ih (b+1) right (fun z => f (true,z)) hright
        obtain ⟨q,hq,hqfit⟩ := ih b left
          (fun z => eval p z ^^ f (false,z)) hminor
        have hq' := degree_mono q b (b+1) (by omega) hq
        refine ⟨.split (xorPoly p q) q,⟨xorPoly_degree p q (b+1) hp hq',hq⟩,?_⟩
        intro x hx
        obtain ⟨bit,z⟩ := x
        cases bit with
        | false =>
          have hz : z∈left := fiber_contains false xs z hx
          simp [eval,xorPoly_eval,hqfit z hz,xor_cancel]
        | true =>
          have hz : z∈right := fiber_contains true xs z hx
          simp only [eval,xorPoly_eval,Bool.true_and]
          rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false,hpfit z hz]

/-- All distinct actual old-project patterns form a finite set on
which every Boolean predicate is degree-b representable whenever the
pattern count is below the threshold. In particular the predicate can
be a fiber indicator or a native verifier truth obtained independently.
The interpolation theorem itself needs no native verifier premise. -/
theorem predicate_interpolation (n b : Nat) (patterns : List (Cube n))
    (small : patterns.length<2^(b+1)) :
    ∀ f : Cube n→Bool, ∃ p : Poly n, degreeLE p b ∧
      ∀ x, x∈patterns→eval p x=f x :=
  fun f => interpolate_small n b patterns f small

/-- Expand an actual recursive multilinear polynomial into its
squarefree mask list; every selected term is a genuine monomial. -/
def toTerms : {n : Nat}→Poly n→List (Cube n)
  | 0, .constant c => if c then [()] else []
  | n+1, .split p q =>
    (toTerms p).map (fun m => (false,m)) ++ (toTerms q).map (fun m => (true,m))

theorem terms_append (n : Nat) (xs ys : List (Cube n)) (v : Cube n) :
    termsEval n (xs++ys) v=(termsEval n xs v ^^ termsEval n ys v) := by
  induction xs with
  | nil => simp [termsEval]
  | cons a xs ih => simp [termsEval,ih]

theorem false_prefix_eval (n : Nat) (xs : List (Cube n)) (bit : Bool) (v : Cube n) :
    termsEval (n+1) (xs.map (fun m => (false,m))) (bit,v)=termsEval n xs v := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [termsEval,monomialEval,ih]

theorem true_prefix_eval (n : Nat) (xs : List (Cube n)) (bit : Bool) (v : Cube n) :
    termsEval (n+1) (xs.map (fun m => (true,m))) (bit,v)=
      (bit && termsEval n xs v) := by
  induction xs with
  | nil => cases bit <;> rfl
  | cons a xs ih =>
    simp only [List.map_cons,termsEval,monomialEval,ih]
    cases bit <;> cases ha : monomialEval n a v <;> cases ht : termsEval n xs v <;> decide

/-- The expansion evaluates as the actual original polynomial. -/
theorem toTerms_eval {n : Nat} (p : Poly n) (x : Cube n) :
    termsEval n (toTerms p) x=eval p x := by
  induction p with
  | constant c => cases c <;> rfl
  | @split n p q ihp ihq =>
    obtain ⟨bit,v⟩ := x
    rw [toTerms,terms_append,false_prefix_eval,true_prefix_eval,ihp v,ihq v]
    rfl

/-- A zero recursive polynomial expands to an empty term list.
This is used for the zero degree-cap side condition. -/
theorem toTerms_zero {n : Nat} (p : Poly n) (hz : isZero p) : toTerms p=[] := by
  induction p with
  | constant c =>
    have hc : c=false := hz ()
    simp [toTerms,hc]
  | @split n p q ihp ihq =>
    have hp : isZero p := fun z => by simpa [eval] using hz (false,z)
    have hq : isZero q := fun z => by simpa [eval,hp z] using hz (true,z)
    simp [toTerms,ihp hp,ihq hq]

/-- Every squarefree monomial in the expansion respects the actual
degree cap of the polynomial. -/
theorem toTerms_degree {n : Nat} (p : Poly n) (b : Nat)
    (degree : degreeLE p b) : ∀ m, m∈toTerms p→maskDegree n m≤b := by
  induction p generalizing b with
  | constant c =>
    intro m hm
    simp [maskDegree]
  | @split n p q ihp ihq =>
    intro m hm
    rw [toTerms,List.mem_append] at hm
    rcases hm with hm|hm
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      have h0 : degreeLE p b := by cases b <;> exact degree.1
      have hb := ihp b h0 a ha
      simpa [maskDegree] using hb
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      cases b with
      | zero =>
        have hz := toTerms_zero q degree.2
        rw [hz] at ha
        simp at ha
      | succ b =>
        have hb := ihq b degree.2 a ha
        simp [maskDegree]
        omega

/-- Actual monomial interpolation form: every predicate on fewer than
2^(b+1) supplied Boolean patterns agrees there with an explicit XOR
of degree≤b squarefree monomials. -/
theorem monomial_interpolation (n b : Nat) (patterns : List (Cube n))
    (small : patterns.length<2^(b+1)) (f : Cube n→Bool) :
    ∃ terms : List (Cube n), (∀ m, m∈terms→maskDegree n m≤b) ∧
      ∀ x, x∈patterns→termsEval n terms x=f x := by
  obtain ⟨p,hp,hfit⟩ := interpolate_small n b patterns f small
  exact ⟨toTerms p,toTerms_degree p b hp,fun x hx =>
    (toTerms_eval p x).trans (hfit x hx)⟩

/-- A relative Boolean function space on an explicit sample, with
actual XOR closure and membership depending only on sampled values.
This abstracts the already certified joint-feature span. -/
structure RelativeSpace {B : Type} (sample : List B) (inSpace : (B→Bool)→Prop) where
  zero : inSpace (fun _ => false)
  add : ∀ f g, inSpace f→inSpace g→inSpace (fun y => f y ^^ g y)
  relative : ∀ f g, (∀ y, y∈sample→f y=g y)→inSpace f→inSpace g

/-- If actual degree≤b project monomials belong to the relative joint
feature space and the actual project pattern count is below 2^(b+1),
then every predicate factoring through the project belongs to it.
No premise on a uniform verifier degree is needed. -/
theorem prefix_space_cover {B : Type} (n b : Nat)
    (sample : List B) (project : B→Cube n) (patterns : List (Cube n))
    (cover : ∀ y, y∈sample→project y∈patterns)
    (small : patterns.length<2^(b+1))
    (inSpace : (B→Bool)→Prop) (space : RelativeSpace sample inSpace)
    (monomialIn : ∀ m, maskDegree n m≤b→
      inSpace (fun y => monomialEval n m (project y)))
    (f : Cube n→Bool) :
    inSpace (fun y => f (project y)) := by
  obtain ⟨terms,hdegree,hfit⟩ := monomial_interpolation n b patterns small f
  have sumIn (ts : List (Cube n)) (hd : ∀ m, m∈ts→maskDegree n m≤b) :
      inSpace (fun y => termsEval n ts (project y)) := by
    induction ts with
    | nil => exact space.zero
    | cons m rest ih =>
      exact space.add _ _ (monomialIn m (hd m (by simp)))
        (ih (fun a ha => hd a (List.mem_cons_of_mem _ ha)))
  exact space.relative _ _ (fun y hy => hfit _ (cover y hy)) (sumIn terms hdegree)

/-- A genuinely escaping project predicate therefore forces at least
one actual squarefree conjunction of at most b original project bits
to escape the same relative feature space. This is a checked finite
existence implication, not a claim that the original selector chooses
the escaping conjunction's associated word. -/
theorem prefix_escape_support {B : Type} (n b : Nat)
    (sample : List B) (project : B→Cube n) (patterns : List (Cube n))
    (cover : ∀ y, y∈sample→project y∈patterns)
    (small : patterns.length<2^(b+1))
    (inSpace : (B→Bool)→Prop) (space : RelativeSpace sample inSpace)
    (f : Cube n→Bool) (escape : ¬inSpace (fun y => f (project y))) :
    ∃ m, maskDegree n m≤b ∧
      ¬inSpace (fun y => monomialEval n m (project y)) := by
  by_cases h : ∃ m, maskDegree n m≤b ∧
      ¬inSpace (fun y => monomialEval n m (project y))
  · exact h
  · exfalso
    apply escape
    apply prefix_space_cover n b sample project patterns cover small inSpace space
    intro m hm
    by_cases hi : inSpace (fun y => monomialEval n m (project y))
    · exact hi
    · exact False.elim (h ⟨m,hm,hi⟩)

end ATG.PatternInterpolation
#print axioms ATG.PatternInterpolation.prefix_space_cover
#print axioms ATG.PatternInterpolation.prefix_escape_support
#print axioms ATG.PatternInterpolation.monomial_interpolation
#print axioms ATG.PatternInterpolation.interpolate_small
#print axioms ATG.PatternInterpolation.predicate_interpolation
