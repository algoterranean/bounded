import ProductFingerprint

namespace ATG.PolynomialRoots
open ATG.ProductFingerprint

/-- Signed coefficient polynomial, ascending degree order. -/
def evaluate (x : Int) : List Int→Int
  | [] => 0
  | a::rest => a+x*evaluate x rest

def allZero (p : List Int) : Prop := ∀ a, a∈p→a=0

/-- Synthetic divided difference about r. For a length-d+1
polynomial this constructs a coefficient list of length d. -/
def quotient (r : Int) : List Int→List Int
  | [] => []
  | [_] => []
  | _::b::rest => evaluate r (b::rest)::quotient r (b::rest)

theorem quotient_length (r : Int) (p : List Int) :
    (quotient r p).length=p.length-1 := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      simp only [quotient,List.length_cons] at *
      omega

/-- Exact factor identity without division in the coefficient ring.
It holds even before r is known to be a root. -/
theorem divided_difference (r x : Int) (p : List Int) :
    evaluate x p-evaluate r p=(x-r)*evaluate x (quotient r p) := by
  induction p with
  | nil => simp [evaluate,quotient]
  | cons a rest ih =>
    cases rest with
    | nil => simp [evaluate,quotient]
    | cons b rest =>
      have h := ih
      change (a+x*evaluate x (b::rest))-(a+r*evaluate r (b::rest)) =
        (x-r)*(evaluate r (b::rest)+x*evaluate x (quotient r (b::rest)))
      have hmul := congrArg (fun y : Int => x*y) h
      change x*(evaluate x (b::rest)-evaluate r (b::rest)) =
        x*((x-r)*evaluate x (quotient r (b::rest))) at hmul
      rw [Int.mul_sub] at hmul
      rw [Int.mul_add]
      have he : (x-r)*(x*evaluate x (quotient r (b::rest))) =
          x*((x-r)*evaluate x (quotient r (b::rest))) := by ac_rfl
      rw [he,←hmul,Int.sub_mul]
      omega

theorem evaluate_zero (p : List Int) (hz : allZero p) (x : Int) :
    evaluate x p=0 := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    have ha := hz a (by simp)
    have hr := ih (fun a ha => hz a (List.mem_cons_of_mem _ ha))
    simp [evaluate,ha,hr]

/-- If the divided difference is the zero polynomial and r is a root,
then the original coefficient list is identically zero. This prevents
a nonzero polynomial from disappearing during root removal. -/
theorem quotient_zero_implies_zero (r : Int) (p : List Int)
    (root : evaluate r p=0) (hz : allZero (quotient r p)) :
    allZero p := by
  induction p with
  | nil => simp [allZero]
  | cons a rest ih =>
    cases rest with
    | nil =>
      have ha : a=0 := by simpa [evaluate] using root
      intro b hb
      simpa [ha] using hb
    | cons b rest =>
      have hq : allZero (quotient r (b::rest)) :=
        fun a ha => hz a (List.mem_cons_of_mem _ ha)
      have hr : evaluate r (b::rest)=0 := hz _ (by simp [quotient])
      have htail := ih hr hq
      have ha : a=0 := by
        change a+r*evaluate r (b::rest)=0 at root
        rw [hr,Int.mul_zero,Int.add_zero] at root
        exact root
      intro c hc
      rcases List.mem_cons.mp hc with he|he
      · exact he.trans ha
      · exact htail c he

/-- A nonzero polynomial with N coefficients has fewer than N distinct
roots, proved by successive exact synthetic factor removals. No
interpolation, abstract polynomial degree or field-root-count axiom
is used. -/
theorem polynomial_root_bound (p roots : List Int)
    (nonzero : ¬allZero p) (nd : roots.Nodup)
    (root : ∀ x, x∈roots→evaluate x p=0) :
    roots.length<p.length := by
  generalize hlen : p.length=n
  induction n generalizing p roots with
  | zero =>
    have hp : p=[] := by simpa using hlen
    subst p
    exact False.elim (nonzero (by simp [allZero]))
  | succ n ih =>
    cases roots with
    | nil => simp [hlen]
    | cons r roots =>
      obtain ⟨hnr,hnd⟩ := List.nodup_cons.mp nd
      have hr := root r (by simp)
      have hq : ¬allZero (quotient r p) :=
        fun hz => nonzero (quotient_zero_implies_zero r p hr hz)
      have hqlen : (quotient r p).length=n := by rw [quotient_length,hlen]; omega
      have hroots : ∀ x, x∈roots→evaluate x (quotient r p)=0 := by
        intro x hx
        have h := divided_difference r x p
        rw [root x (List.mem_cons_of_mem _ hx),hr,Int.sub_self] at h
        have hnr' : x-r≠0 := by
          intro he
          have heq := Int.eq_of_sub_eq_zero he
          exact hnr (heq ▸ hx)
        exact (Int.mul_eq_zero.mp h.symm).resolve_left hnr'
      have hb := ih (quotient r p) roots hq hnd hroots hqlen
      simp only [List.length_cons]
      omega

/-- If the second coefficient list is exactly one longer than the
first, its trailing coefficient passes through coefficient addition. -/
theorem coeffAdd_tail (xs ys : List Nat) (c : Nat)
    (h : xs.length=ys.length) :
    coeffAdd xs (ys++[c])=coeffAdd xs ys++[c] := by
  induction xs generalizing ys with
  | nil =>
    have he : ys=[] := by simpa using h.symm
    simp [he,coeffAdd]
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.cons_append,coeffAdd,ih ys (by simpa using h)]

/-- Product polynomials are monic: one final coefficient equal to 1,
with exactly the number of factors of lower coefficients. -/
theorem coefficients_monic (xs : List Nat) :
    ∃ low : List Nat, coefficients xs=low++[1] ∧ low.length=xs.length := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨low,hlow,hlen⟩ := ih
    let q := coeffAdd ((low++[1]).map (fun c => a*c)) (0::low)
    refine ⟨q,?_,?_⟩
    · rw [coefficients,mulLinear,hlow]
      change coeffAdd ((low++[1]).map (fun c => a*c)) ((0::low)++[1])=q++[1]
      apply coeffAdd_tail
      simp
    · dsimp [q]
      rw [coeffAdd_length,List.length_map,List.length_append,List.length_cons,hlen]
      simp [hlen]

theorem evalInt_append (x : Int) (a b : List Nat) :
    evalInt x (a++b)=evalInt x a+x^a.length*evalInt x b := by
  induction a with
  | nil => simp [evalInt]
  | cons c a ih =>
    simp only [List.cons_append,evalInt,ih,Int.mul_add,List.length_cons,Int.pow_succ]
    ac_rfl

/-- Signed difference of matched lower coefficients. -/
def difference : List Nat→List Nat→List Int
  | a::as,b::bs => (Int.ofNat a-Int.ofNat b)::difference as bs
  | _,_ => []

theorem difference_length (xs ys : List Nat) (hlen : xs.length=ys.length) :
    (difference xs ys).length=xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys => simp [difference,ih ys (by simpa using hlen)]

theorem difference_eval (x : Int) (xs ys : List Nat) (hlen : xs.length=ys.length) :
    evaluate x (difference xs ys)=evalInt x xs-evalInt x ys := by
  induction xs generalizing ys with
  | nil =>
    have h : ys=[] := by simpa using hlen.symm
    simp [h,difference,evaluate,evalInt]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      simp only [difference,evaluate,evalInt,ih ys (by simpa using hlen),Int.mul_sub]
      omega

theorem difference_zero_eq (xs ys : List Nat) (hlen : xs.length=ys.length)
    (hz : allZero (difference xs ys)) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have ha := hz (Int.ofNat a-Int.ofNat b) (by simp [difference])
      have he : a=b := Int.ofNat_inj.mp (Int.eq_of_sub_eq_zero ha)
      have ht : allZero (difference xs ys) := fun c hc =>
        hz c (List.mem_cons_of_mem _ hc)
      rw [he,ih ys (by simpa using hlen) ht]

/-- Equality at N distinct integer evaluation points suffices for
equal-sized product lists: the two leading monic terms cancel, leaving
a signed difference of at most N coefficients, whose N roots force
all coefficients to zero. -/
theorem multiple_evaluations_coefficients (xs ys : List Nat) (points : List Int)
    (hlen : xs.length=ys.length) (hpoints : points.length=xs.length)
    (nd : points.Nodup) (he : ∀ x, x∈points→intProduct x xs=intProduct x ys) :
    coefficients xs=coefficients ys := by
  obtain ⟨a,ha,hal⟩ := coefficients_monic xs
  obtain ⟨b,hb,hbl⟩ := coefficients_monic ys
  have hab : a.length=b.length := by omega
  have hr : ∀ x, x∈points → evaluate x (difference a b)=0 := by
    intro x hx
    have hp := he x hx
    rw [←evalInt_coefficients,←evalInt_coefficients,ha,hb,
      evalInt_append,evalInt_append,hab] at hp
    rw [difference_eval x a b hab]
    omega
  have hz : allZero (difference a b) := by
    by_cases h : allZero (difference a b)
    · exact h
    · have hbound := polynomial_root_bound (difference a b) points h nd hr
      rw [difference_length a b hab,hal,hpoints] at hbound
      omega
  rw [ha,hb,difference_zero_eq a b hab hz]

/-- Deterministic multi-point product fingerprint is exact multiset
equality, using Z513's independently verified coefficient-root
multiplicity theorem to transport coefficient equality. -/
theorem multiple_evaluations_perm (xs ys : List Nat) (points : List Int)
    (hlen : xs.length=ys.length) (hpoints : points.length=xs.length)
    (nd : points.Nodup) (he : ∀ x, x∈points→intProduct x xs=intProduct x ys) :
    xs.Perm ys := by
  have hc := multiple_evaluations_coefficients xs ys points hlen hpoints nd he
  let B := max (fingerprint 1 xs) (fingerprint 1 ys)+1
  have hx : fingerprint 1 xs<B := by
    have h := Nat.le_max_left (fingerprint 1 xs) (fingerprint 1 ys)
    dsimp [B]; omega
  have hy : fingerprint 1 ys<B := by
    have h := Nat.le_max_right (fingerprint 1 xs) (fingerprint 1 ys)
    dsimp [B]; omega
  have hp := congrArg (evalNat B) hc
  rw [evalNat_coefficients,evalNat_coefficients] at hp
  exact fingerprint_injective_perm B xs ys hlen hx hy hp

/-- Evaluation at a nonnegative integer point is just the original
natural product, not a modular field computation. -/
theorem intProduct_nat (x : Nat) (xs : List Nat) :
    intProduct (Int.ofNat x) xs=Int.ofNat (fingerprint x xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [intProduct,fingerprint,ih]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul]

/-- Concrete deterministic evaluation grid 0,...,N-1, exactly N
points; no probabilistic collision or large-base assumption. -/
theorem natural_grid_iff (xs ys : List Nat) (N : Nat)
    (hx : xs.length=N) (hy : ys.length=N) :
    (∀ i : Nat, i<N → fingerprint i xs=fingerprint i ys) ↔ xs.Perm ys := by
  constructor
  · intro he
    let points := (List.range N).map Int.ofNat
    have hnd : points.Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      change ((List.range N).map Int.ofNat).Pairwise _
      rw [List.pairwise_map]
      apply (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp
      intro a b hn he
      exact hn (Int.ofNat_inj.mp he)
    have hcount : points.length=xs.length := by simp [points,hx]
    have hp : ∀ p, p∈points → intProduct p xs=intProduct p ys := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      have hi' := List.mem_range.mp hi
      rw [intProduct_nat,intProduct_nat,he i hi']
    exact multiple_evaluations_perm xs ys points (hx.trans hy.symm) hcount hnd hp
  · intro hp i _
    exact fingerprint_perm i hp

/-- Every natural grid evaluation has ordinary polynomial-bit
magnitude under the supplied bound N+U≤2^w. This is independent of
large-base coefficient dominance in the proof of uniqueness. -/
theorem natural_grid_magnitude (xs : List Nat) (N U w i : Nat)
    (hlen : xs.length=N) (hi : i<N) (hU : N+U≤2^w)
    (bound : ∀ a, a∈xs→a≤U) :
    fingerprint i xs≤2^(w*N) := by
  have h := fingerprint_bound i U xs bound
  rw [hlen] at h
  apply Nat.le_trans h
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by omega) N

end ATG.PolynomialRoots
#print axioms ATG.PolynomialRoots.natural_grid_iff
#print axioms ATG.PolynomialRoots.natural_grid_magnitude
#print axioms ATG.PolynomialRoots.polynomial_root_bound
#print axioms ATG.PolynomialRoots.multiple_evaluations_coefficients
#print axioms ATG.PolynomialRoots.multiple_evaluations_perm
