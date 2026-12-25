import Std

namespace ATG.BooleanCubeDistance

/-- Explicit finite cube, with one leading coordinate and a tail. -/
def Cube : Nat→Type
  | 0 => Unit
  | n+1 => Bool×Cube n

/-- Counting measure on the whole cube (not a sampled distribution). -/
def weight : (n : Nat)→(Cube n→Bool)→Nat
  | 0, f => if f () then 1 else 0
  | n+1, f =>
    weight n (fun x => f (false,x)) + weight n (fun x => f (true,x))

theorem weight_congr (n : Nat) (f g : Cube n→Bool) (h : ∀ x, f x=g x) :
    weight n f=weight n g := by rw [funext h]

theorem weight_mono (n : Nat) (f g : Cube n→Bool)
    (h : ∀ x, f x=true→g x=true) : weight n f≤weight n g := by
  induction n with
  | zero =>
    change (if f () then 1 else 0)≤(if g () then 1 else 0)
    cases he : f ()
    · simp [he]
    · simp [he,h () he]
  | succ n ih =>
    exact Nat.add_le_add (ih _ _ (fun x => h (false,x)))
      (ih _ _ (fun x => h (true,x)))

theorem weight_xor_le (n : Nat) (f g : Cube n→Bool) :
    weight n (fun x => f x ^^ g x)≤weight n f+weight n g := by
  induction n with
  | zero =>
    change (if f () ^^ g () then 1 else 0)≤
      (if f () then 1 else 0)+(if g () then 1 else 0)
    cases hf : f () <;> cases hg : g () <;> decide
  | succ n ih =>
    have h0 := ih (fun x => f (false,x)) (fun x => g (false,x))
    have h1 := ih (fun x => f (true,x)) (fun x => g (true,x))
    simp only [weight]
    omega

theorem xor_cancel (a b : Bool) : (a ^^ (a ^^ b))=b := by
  cases a <;> cases b <;> decide

/-- A recursive multilinear polynomial is the standard decomposition
P(x,z)=P0(z)+x P1(z) over GF(2). -/
inductive Poly : Nat→Type where
  | constant : Bool→Poly 0
  | split {n : Nat} : Poly n→Poly n→Poly (n+1)

def eval : {n : Nat}→Poly n→Cube n→Bool
  | 0, .constant a, _ => a
  | n+1, .split p q, x =>
    eval p x.2 ^^ (x.1 && eval q x.2)

def isZero {n : Nat} (p : Poly n) : Prop := ∀ x, eval p x=false

def nonzero {n : Nat} (p : Poly n) : Prop := ∃ x, eval p x=true

/-- Checked degree cap: the coefficient of the leading variable must
have degree one lower, and at cap zero it is identically zero. -/
def degreeLE : {n : Nat}→Poly n→Nat→Prop
  | 0, .constant _, _ => True
  | n+1, .split p q, 0 => degreeLE p 0 ∧ isZero q
  | n+1, .split p q, b+1 => degreeLE p (b+1) ∧ degreeLE q b

/-- Truth table weight of the split polynomial, exactly its two
Boolean restrictions. -/
theorem split_weight {n : Nat} (p q : Poly n) :
    weight (n+1) (eval (.split p q)) =
      weight n (eval p)+weight n (fun x => eval p x ^^ eval q x) := by
  change weight n (fun x => eval (.split p q) (false,x))+
    weight n (fun x => eval (.split p q) (true,x)) = _
  have h0 : (fun x => eval (.split p q) (false,x))=eval p := by
    funext x
    simp [eval]
  have h1 : (fun x => eval (.split p q) (true,x))=(fun x => eval p x ^^ eval q x) := by
    funext x
    simp [eval]
  rw [h0,h1]

theorem nonzero_of_not_zero {n : Nat} (p : Poly n) (h : ¬isZero p) :
    nonzero p := by
  by_cases h' : nonzero p
  · exact h'
  · exfalso
    apply h
    intro x
    cases he : eval p x
    · rfl
    · exact False.elim (h' ⟨x,he⟩)

/-- Reed-Muller minimum-weight lower bound, proved by recursion on
the actual multilinear tree. Natural subtraction handles b≥n too
(the resulting bound is one). -/
theorem minimum_weight {n : Nat} (p : Poly n) (b : Nat)
    (degree : degreeLE p b) (nz : nonzero p) :
    2^(n-b)≤weight n (eval p) := by
  induction p generalizing b with
  | constant c =>
    obtain ⟨x,hx⟩ := nz
    have hc : c=true := hx
    simp [weight,eval,hc]
  | @split n p q ihp ihq =>
    have hp : degreeLE p b := by
      cases b <;> exact degree.1
    rw [split_weight]
    by_cases hq : isZero q
    · have hxor : (fun x => eval p x ^^ eval q x)=eval p := by
        funext x
        simp [hq x]
      rw [hxor]
      have hpnz : nonzero p := by
        obtain ⟨x,hx⟩ := nz
        refine ⟨x.2,?_⟩
        simpa [eval,hq x.2] using hx
      have hweight := ihp b hp hpnz
      have he : n+1-b≤n-b+1 := by omega
      have hpow := Nat.pow_le_pow_right (show 0<2 by decide) he
      rw [Nat.pow_succ] at hpow
      omega
    · cases b with
      | zero => exact False.elim (hq degree.2)
      | succ b =>
        have hqDegree : degreeLE q b := degree.2
        have hweight := ihq b hqDegree (nonzero_of_not_zero q hq)
        have hx := weight_xor_le n (eval p) (fun x => eval p x ^^ eval q x)
        have hcancel : (fun x => eval p x ^^ (eval p x ^^ eval q x))=eval q := by
          funext x
          exact xor_cancel _ _
        rw [hcancel] at hx
        have he : n+1-(b+1)=n-b := by omega
        rw [he]
        exact Nat.le_trans hweight hx

/-- The successful cube subset can be any Boolean mask, including an
arbitrary erasure pattern. If fewer than 2^(n-b) points are erased,
no nonzero degree-b polynomial can vanish at every remaining point. -/
theorem erasure_stability {n : Nat} (p : Poly n) (b : Nat)
    (degree : degreeLE p b) (success : Cube n→Bool)
    (erased : weight n (fun x => !(success x))<2^(n-b))
    (vanishes : ∀ x, success x=true→eval p x=false) :
    isZero p := by
  intro x
  cases he : eval p x
  · rfl
  · exfalso
    have hm := minimum_weight p b degree ⟨x,he⟩
    have hle := weight_mono n (eval p) (fun x => !(success x)) (fun y hy => by
      cases hs : success y
      · simp [hs]
      · have h := vanishes y hs
        rw [hy] at h
        contradiction)
    omega

/-- Explicit enumeration of every Boolean cube point. -/
def points : (n : Nat)→List (Cube n)
  | 0 => [()]
  | n+1 => (points n).map (fun x => (false,x)) ++
      (points n).map (fun x => (true,x))

theorem points_length (n : Nat) : (points n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [points,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem points_complete (n : Nat) (x : Cube n) : x∈points n := by
  induction n with
  | zero => cases x; simp [points]
  | succ n ih =>
    obtain ⟨b,tail⟩ := x
    rw [points,List.mem_append]
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨tail,ih tail,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨tail,ih tail,rfl⟩)

theorem points_nodup (n : Nat) : (points n).Nodup := by
  induction n with
  | zero => simp [points]
  | succ n ih =>
    rw [points,List.nodup_append]
    have hm (b : Bool) : ((points n).map (fun x => (b,x))).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      apply (List.nodup_iff_pairwise_ne.mp ih).imp
      intro a b hn he
      exact hn (congrArg Prod.snd he)
    refine ⟨hm false,hm true,?_⟩
    intro a ha b hb he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    have h := congrArg Prod.fst he
    contradiction

theorem filter_map_length {A B : Type} (p : B→Bool) (f : A→B) (xs : List A) :
    ((xs.map f).filter p).length=(xs.filter (fun x => p (f x))).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p (f a) <;> simp [List.filter,h,ih]

/-- The recursive weight really is the cardinality of the marked
distinct cube points, not a formal numerical surrogate. -/
theorem weight_counts (n : Nat) (f : Cube n→Bool) :
    weight n f=((points n).filter f).length := by
  induction n with
  | zero =>
    change (if f () then 1 else 0)=([()].filter f).length
    cases h : f () <;> simp [h]
  | succ n ih =>
    change weight n (fun x => f (false,x))+weight n (fun x => f (true,x))=_
    rw [points,List.filter_append,List.length_append,filter_map_length,filter_map_length,
      ih (fun x => f (false,x)),ih (fun x => f (true,x))]

/-- Concrete zero polynomial, and coefficientwise XOR, preserving
the recursive multilinear representation. -/
def zeroPoly : (n : Nat)→Poly n
  | 0 => .constant false
  | n+1 => .split (zeroPoly n) (zeroPoly n)

def xorPoly : {n : Nat}→Poly n→Poly n→Poly n
  | 0, .constant a, .constant b => .constant (a ^^ b)
  | n+1, .split p q, .split r s => .split (xorPoly p r) (xorPoly q s)

theorem zeroPoly_eval (n : Nat) : isZero (zeroPoly n) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp [zeroPoly,eval,ih x.2]

theorem zeroPoly_degree (n b : Nat) : degreeLE (zeroPoly n) b := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih =>
    cases b with
    | zero => exact ⟨ih 0,zeroPoly_eval n⟩
    | succ b => exact ⟨ih (b+1),ih b⟩

theorem xorPoly_eval {n : Nat} (p q : Poly n) (x : Cube n) :
    eval (xorPoly p q) x=(eval p x ^^ eval q x) := by
  induction p with
  | constant a => cases q; rfl
  | @split n p r ihp ihr =>
    cases q with
    | split q s =>
      simp only [xorPoly,eval,ihp q x.2,ihr s x.2]
      cases h : x.1 <;> cases h1 : eval p x.2 <;>
        cases h2 : eval q x.2 <;> cases h3 : eval r x.2 <;>
        cases h4 : eval s x.2 <;> decide

theorem xorPoly_degree {n : Nat} (p q : Poly n) (b : Nat)
    (hp : degreeLE p b) (hq : degreeLE q b) :
    degreeLE (xorPoly p q) b := by
  induction p generalizing b with
  | constant a => cases q; trivial
  | @split n p r ihp ihr =>
    cases q with
    | split q s =>
      cases b with
      | zero =>
        refine ⟨ihp q 0 hp.1 hq.1,?_⟩
        intro x
        rw [xorPoly_eval,hp.2 x,hq.2 x]
        rfl
      | succ b => exact ⟨ihp q (b+1) hp.1 hq.1,ihr s b hp.2 hq.2⟩

/-- Each monomial is a bit mask of the selected variables. Its size
is the exact count of marked coordinates, with no repeated variable. -/
def maskDegree : (n : Nat)→Cube n→Nat
  | 0, _ => 0
  | n+1, m => (if m.1 then 1 else 0)+maskDegree n m.2

def monomialEval : (n : Nat)→Cube n→Cube n→Bool
  | 0, _, _ => true
  | n+1, m, x => (!m.1 || x.1) && monomialEval n m.2 x.2

def monomialPoly : (n : Nat)→Cube n→Poly n
  | 0, _ => .constant true
  | n+1, m =>
    if m.1 then .split (zeroPoly n) (monomialPoly n m.2)
    else .split (monomialPoly n m.2) (zeroPoly n)

theorem monomialPoly_eval (n : Nat) (m x : Cube n) :
    eval (monomialPoly n m) x=monomialEval n m x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : m.1
    · simp [monomialPoly,h,eval,monomialEval,zeroPoly_eval n x.2,ih]
    · simp [monomialPoly,h,eval,monomialEval,zeroPoly_eval n x.2,ih]

theorem monomialPoly_degree (n : Nat) (m : Cube n) (b : Nat)
    (h : maskDegree n m≤b) : degreeLE (monomialPoly n m) b := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih =>
    cases hm : m.1
    · have ht : maskDegree n m.2≤b := by simpa [maskDegree,hm] using h
      rw [monomialPoly,if_neg (by simp [hm])]
      cases b with
      | zero => exact ⟨ih m.2 0 ht,zeroPoly_eval n⟩
      | succ b => exact ⟨ih m.2 (b+1) ht,zeroPoly_degree n b⟩
    · have ht : 1+maskDegree n m.2≤b := by simpa [maskDegree,hm] using h
      rw [monomialPoly,if_pos (by simp [hm])]
      cases b with
      | zero => omega
      | succ b => exact ⟨zeroPoly_degree n (b+1),ih m.2 b (by omega)⟩

def termsPoly (n : Nat) : List (Cube n)→Poly n
  | [] => zeroPoly n
  | m::rest => xorPoly (monomialPoly n m) (termsPoly n rest)

def termsEval (n : Nat) : List (Cube n)→Cube n→Bool
  | [], _ => false
  | m::rest, x => monomialEval n m x ^^ termsEval n rest x

theorem termsPoly_eval (n : Nat) (terms : List (Cube n)) (x : Cube n) :
    eval (termsPoly n terms) x=termsEval n terms x := by
  induction terms with
  | nil => exact zeroPoly_eval n x
  | cons m rest ih =>
    rw [termsPoly,xorPoly_eval,monomialPoly_eval,ih,termsEval]

theorem termsPoly_degree (n : Nat) (terms : List (Cube n)) (b : Nat)
    (h : ∀ m, m∈terms→maskDegree n m≤b) :
    degreeLE (termsPoly n terms) b := by
  induction terms with
  | nil => exact zeroPoly_degree n b
  | cons m rest ih =>
    exact xorPoly_degree _ _ b (monomialPoly_degree n m b (h m (by simp)))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- Direct squarefree moment-functional erasure theorem: any XOR
of at-most-b-variable monomial evaluations that vanishes on all
retained cube points is identically zero when the number of erased
points is below the exact minimum-weight threshold. -/
theorem moment_erasure (n b : Nat) (terms : List (Cube n))
    (degree : ∀ m, m∈terms→maskDegree n m≤b)
    (success : Cube n→Bool)
    (erased : ((points n).filter (fun x => !(success x))).length<2^(n-b))
    (vanishes : ∀ x, success x=true→termsEval n terms x=false) :
    ∀ x, termsEval n terms x=false := by
  have herr : weight n (fun x => !(success x))<2^(n-b) := by rw [weight_counts]; exact erased
  have hzero := erasure_stability (termsPoly n terms) b
    (termsPoly_degree n terms b degree) success herr
    (fun x hx => (termsPoly_eval n terms x).trans (vanishes x hx))
  intro x
  rw [← termsPoly_eval]
  exact hzero x

theorem weight_zero (n : Nat) : weight n (fun _ => false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [weight,ih]

theorem maskDegree_le (n : Nat) (m : Cube n) : maskDegree n m≤n := by
  induction n with
  | zero => simp [maskDegree]
  | succ n ih =>
    have h := ih m.2
    cases hm : m.1 <;> simp [maskDegree,hm] <;> omega

/-- The weight bound is tight for each individual degree-b squarefree
monomial: precisely all assignments setting its marked bits to one. -/
theorem monomial_exact_weight (n : Nat) (m : Cube n) :
    weight n (monomialEval n m)=2^(n-maskDegree n m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := maskDegree_le n m.2
    cases hm : m.1
    · have h0 : (fun x : Cube n => monomialEval (n+1) m (false,x))=
          monomialEval n m.2 := by funext x; simp [monomialEval,hm]
      have h1 : (fun x : Cube n => monomialEval (n+1) m (true,x))=
          monomialEval n m.2 := by funext x; simp [monomialEval,hm]
      change weight n (fun x => monomialEval (n+1) m (false,x))+
        weight n (fun x => monomialEval (n+1) m (true,x))=_
      rw [h0,h1,ih m.2]
      simp only [maskDegree,hm,Bool.false_eq_true,if_false,Nat.zero_add]
      have he : n+1-maskDegree n m.2=n-maskDegree n m.2+1 := by omega
      rw [he,Nat.pow_succ]
      omega
    · have h0 : (fun x : Cube n => monomialEval (n+1) m (false,x))=
          (fun _ => false) := by funext x; simp [monomialEval,hm]
      have h1 : (fun x : Cube n => monomialEval (n+1) m (true,x))=
          monomialEval n m.2 := by funext x; simp [monomialEval,hm]
      change weight n (fun x => monomialEval (n+1) m (false,x))+
        weight n (fun x => monomialEval (n+1) m (true,x))=_
      rw [h0,h1,weight_zero,ih m.2,Nat.zero_add]
      simp only [maskDegree,hm,if_true]
      have he : n+1-(1+maskDegree n m.2)=n-maskDegree n m.2 := by omega
      rw [he]

end ATG.BooleanCubeDistance
#print axioms ATG.BooleanCubeDistance.monomial_exact_weight
#print axioms ATG.BooleanCubeDistance.moment_erasure
#print axioms ATG.BooleanCubeDistance.minimum_weight
#print axioms ATG.BooleanCubeDistance.erasure_stability
#print axioms ATG.BooleanCubeDistance.weight_counts
