import Std

namespace ATG.MonomialComposition

variable {A : Type} [DecidableEq A]

/-- Actual squarefree support reduction: keep the membership of a
list, not the multiplicity of coordinates. -/
def unionNormalize : List A→List A
  | [] => []
  | a::xs =>
    let rest := unionNormalize xs
    if a∈rest then rest else a::rest

theorem normalize_spec (xs : List A) :
    (unionNormalize xs).Nodup ∧ (unionNormalize xs).length≤xs.length ∧
      ∀ a, a∈unionNormalize xs ↔ a∈xs := by
  induction xs with
  | nil => simp [unionNormalize]
  | cons a xs ih =>
    obtain ⟨hnd,hlen,hm⟩ := ih
    by_cases h : a∈unionNormalize xs
    · simp only [unionNormalize,h,if_pos]
      refine ⟨hnd,by simp; omega,?_⟩
      intro x
      constructor
      · intro hx; exact List.mem_cons_of_mem a ((hm x).mp hx)
      · intro hx
        rcases List.mem_cons.mp hx with he|he
        · exact he.symm ▸ h
        · exact (hm x).mpr he
    · rw [unionNormalize,if_neg h]
      refine ⟨List.nodup_cons.mpr ⟨h,hnd⟩,by simp; omega,?_⟩
      intro x
      simp only [List.mem_cons,hm]

/-- Monomial evaluation as an actual conjunction of selected base bits.
Repeated coordinates do not alter the Boolean value. -/
def monomial (support : List A) (v : A→Bool) : Bool := support.all v

def productOfMonomials (factors : List (List A)) (v : A→Bool) : Bool :=
  factors.all (fun S => monomial S v)

def monomialUnion (factors : List (List A)) : List A :=
  unionNormalize factors.flatten

/-- Exact evaluation of the product before removing repeated
coordinates. Empty lists implement the constant one feature. -/
theorem product_flatten (factors : List (List A)) (v : A→Bool) :
    productOfMonomials factors v=monomial factors.flatten v := by
  induction factors with
  | nil => rfl
  | cons S rest ih =>
    simp only [productOfMonomials,List.all_cons] at *
    simp only [List.flatten_cons,monomial,List.all_append]
    exact congrArg (fun b => S.all v && b) ih

/-- Removing repeated support indices preserves the genuine monomial
evaluation via equality of membership, not a polynomial identity axiom. -/
theorem monomial_normalize (support : List A) (v : A→Bool) :
    monomial (unionNormalize support) v=monomial support v := by
  have hm := (normalize_spec support).2.2
  unfold monomial
  cases h1 : (unionNormalize support).all v <;>
    cases h2 : support.all v
  · rfl
  · have ht := List.all_eq_true.mp h2
    have h := List.all_eq_true.mpr (fun x hx => ht x ((hm x).mp hx))
    rw [h1] at h
    contradiction
  · have ht := List.all_eq_true.mp h1
    have h := List.all_eq_true.mpr (fun x hx => ht x ((hm x).mpr hx))
    rw [h2] at h
    contradiction
  · rfl

/-- Product of degree-d bit conjunctions is exactly the squarefree
monomial of their support union, over the genuine Boolean values. -/
theorem product_union (factors : List (List A)) (v : A→Bool) :
    productOfMonomials factors v=monomial (monomialUnion factors) v := by
  rw [product_flatten,monomialUnion,monomial_normalize]

theorem union_membership (factors : List (List A)) (a : A) :
    a∈monomialUnion factors ↔ ∃ S, S∈factors ∧ a∈S := by
  unfold monomialUnion
  exact ((normalize_spec factors.flatten).2.2 a).trans List.mem_flatten

/-- Total factor support length bound, with no disjointness premise. -/
theorem flatten_length_bound (factors : List (List A)) (d : Nat)
    (h : ∀ S, S∈factors→S.length≤d) :
    factors.flatten.length≤factors.length*d := by
  induction factors with
  | nil => simp
  | cons S rest ih =>
    have hS := h S (by simp)
    have hr := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Every product of at most b degree-d features has squarefree
degree at most b*d, even when the factors overlap arbitrarily. -/
theorem union_degree_bound (factors : List (List A)) (b d : Nat)
    (hb : factors.length≤b) (hd : ∀ S, S∈factors→S.length≤d) :
    (monomialUnion factors).Nodup ∧ (monomialUnion factors).length≤b*d := by
  obtain ⟨hn,hle,_⟩ := normalize_spec factors.flatten
  refine ⟨hn,?_⟩
  exact Nat.le_trans hle (Nat.le_trans (flatten_length_bound factors d hd)
    (Nat.mul_le_mul_right d hb))

/-- Actual chunk decomposition: a support list of size at most b*d
can be partitioned into at most b lists of size at most d. Nodup
supports yield squarefree factors directly. No choice of arbitrary
overlapping subsets is needed. -/
theorem chunk_support (b d : Nat) (S : List A)
    (h : S.length≤b*d) (nd : S.Nodup) :
    ∃ factors : List (List A), factors.length≤b ∧
      (∀ T, T∈factors→T.Nodup ∧ T.length≤d) ∧
      factors.flatten=S := by
  induction b generalizing S with
  | zero =>
    have hlen : S.length=0 := by simpa using h
    have hs : S=[] := List.length_eq_zero_iff.mp hlen
    exact ⟨[],by simp,by simp,by simp [hs]⟩
  | succ b ih =>
    have hdrop : (S.drop d).length≤b*d := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨rest,hrlen,hr,he⟩ :=
      ih (S.drop d) hdrop (nd.sublist (List.drop_sublist _ _))
    refine ⟨S.take d::rest,?_,?_,?_⟩
    · simp only [List.length_cons]
      omega
    · intro T hT
      rcases List.mem_cons.mp hT with he|he
      · subst T
        exact ⟨nd.sublist (List.take_sublist _ _),by
          rw [List.length_take]
          exact Nat.min_le_left _ _⟩
      · exact hr T he
    · rw [List.flatten_cons,he,List.take_append_drop]

/-- Conversely EVERY squarefree monomial of degree at most b*d
is the product of ≤b squarefree factors, each of degree ≤d.
The equality is uniform in the actual base-bit valuation. -/
theorem monomial_cover (b d : Nat) (S : List A)
    (h : S.length≤b*d) (nd : S.Nodup) :
    ∃ factors : List (List A), factors.length≤b ∧
      (∀ T, T∈factors→T.Nodup ∧ T.length≤d) ∧
      (∀ v : A→Bool, productOfMonomials factors v=monomial S v) := by
  obtain ⟨factors,hb,hd,he⟩ := chunk_support b d S h nd
  exact ⟨factors,hb,hd,fun v => by rw [product_flatten,he]⟩

/-- Exact squarefree feature composition theorem. A supplied feature
map agrees on EVERY degree≤d squarefree support with its actual
monomial. Every degree≤bd tag monomial is therefore represented by a
degree≤b product of those genuine features. -/
theorem explicit_feature_composition (b d : Nat) (S : List A)
    (h : S.length≤b*d) (nd : S.Nodup)
    (feature : List A→Bool) (v : A→Bool)
    (agrees : ∀ T, T.Nodup→T.length≤d→feature T=monomial T v) :
    ∃ factors : List (List A), factors.length≤b ∧
      (∀ T, T∈factors→T.Nodup ∧ T.length≤d) ∧
      factors.all feature=monomial S v := by
  obtain ⟨factors,hb,hd,he⟩ := monomial_cover b d S h nd
  refine ⟨factors,hb,hd,?_⟩
  have hlist (xs : List (List A))
      (hx : ∀ T, T∈xs→feature T=monomial T v) :
      xs.all feature=xs.all (fun T => monomial T v) := by
    induction xs with
    | nil => rfl
    | cons T rest ih =>
      simp only [List.all_cons,hx T (by simp),ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))]
  have hagree : factors.all feature=productOfMonomials factors v :=
    hlist factors (fun T hT => agrees T (hd T hT).1 (hd T hT).2)
  rw [hagree,he v]

/-- Ordinary CNF encoding of y↔AND(bits): each (¬y∨x_i) plus the
single reverse clause (y∨¬x_1∨...∨¬x_d). The zero-input conjunction
is the unit y. -/
def andGateOK (y : Bool) (bits : List Bool) : Bool :=
  (bits.all (fun x => !y || x)) && (y || bits.any (fun x => !x))

/-- These actual clause truth tests force exactly the Boolean AND
value, and conversely that value satisfies them all. -/
theorem andGate_exact (y : Bool) (bits : List Bool) :
    andGateOK y bits=true ↔ y=bits.all id := by
  cases y
  · simp only [andGateOK,Bool.not_false,Bool.true_or,Bool.false_or]
    have hall : bits.all (fun _ => true)=true := List.all_eq_true.mpr (by simp)
    rw [hall,Bool.true_and]
    constructor
    · intro h
      obtain ⟨x,hx,hn⟩ := List.any_eq_true.mp h
      cases h' : bits.all id
      · rfl
      · have hh := List.all_eq_true.mp h' x hx
        change x=true at hh
        rw [hh] at hn
        contradiction
    · intro h
      by_cases hn : ∃ x, x∈bits ∧ x=false
      · obtain ⟨x,hx,hf⟩ := hn
        exact List.any_eq_true.mpr ⟨x,hx,by simp [hf]⟩
      · have ht : bits.all id=true := by
          apply List.all_eq_true.mpr
          intro x hx
          cases he : x
          · exact False.elim (hn ⟨x,hx,he⟩)
          · rfl
        rw [ht] at h
        contradiction
  · simp [andGateOK]

/-- A whole finite list of such genuine gate clauses certifies that
the supplied feature outputs agree with the intended monomials on
the corresponding base assignment. -/
theorem gate_feature_agreement (features : List (List A))
    (v : A→Bool) (out : List A→Bool)
    (checked : ∀ S, S∈features→andGateOK (out S) (S.map v)=true) :
    ∀ S, S∈features→out S=monomial S v := by
  intro S hS
  have h := (andGate_exact (out S) (S.map v)).mp (checked S hS)
  simpa [monomial,List.all_map,Function.comp_def] using h

/-- The same explicit take/drop construction retains each chunk as
a sublist of the original support, so any canonical subset order
(for example descending coordinate order) is retained as well. -/
theorem chunk_support_sublist (b d : Nat) (S : List A)
    (h : S.length≤b*d) :
    ∃ factors : List (List A), factors.length≤b ∧
      (∀ T, T∈factors→T.Sublist S ∧ T.length≤d) ∧ factors.flatten=S := by
  induction b generalizing S with
  | zero =>
    have hlen : S.length=0 := by simpa using h
    have hs : S=[] := List.length_eq_zero_iff.mp hlen
    exact ⟨[],by simp,by simp,by simp [hs]⟩
  | succ b ih =>
    have hdrop : (S.drop d).length≤b*d := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at h
      omega
    obtain ⟨rest,hrlen,hr,he⟩ := ih (S.drop d) hdrop
    refine ⟨S.take d::rest,?_,?_,?_⟩
    · simp only [List.length_cons]
      omega
    · intro T hT
      rcases List.mem_cons.mp hT with he|he
      · subst T
        exact ⟨List.take_sublist _ _,by rw [List.length_take]; exact Nat.min_le_left _ _⟩
      · obtain ⟨hs,hlen⟩ := hr T he
        exact ⟨hs.trans (List.drop_sublist _ _),hlen⟩
    · rw [List.flatten_cons,he,List.take_append_drop]

/-- Actual finite advertised feature list. If it contains every
canonical squarefree support of degree ≤d and its AND clauses pass,
every degree ≤bd canonical tag monomial is obtained by a product
of ≤b of those same advertised feature outputs. -/
theorem checked_gate_composition (b d : Nat) (S : List A)
    (order : A→A→Prop) (sorted : S.Pairwise order)
    (nd : S.Nodup) (h : S.length≤b*d)
    (features : List (List A))
    (contains : ∀ T, T.Pairwise order→T.Nodup→T.length≤d→T∈features)
    (v : A→Bool) (out : List A→Bool)
    (checked : ∀ T, T∈features→andGateOK (out T) (T.map v)=true) :
    ∃ factors : List (List A), factors.length≤b ∧
      (∀ T, T∈factors→T∈features) ∧ factors.all out=monomial S v := by
  obtain ⟨factors,hb,hd,he⟩ := chunk_support_sublist b d S h
  have hmembers : ∀ T, T∈factors→T∈features := fun T hT => by
    obtain ⟨hs,hsize⟩ := hd T hT
    exact contains T (List.Pairwise.sublist hs sorted) (nd.sublist hs) hsize
  have hgate := gate_feature_agreement features v out checked
  have hlist (xs : List (List A))
      (hx : ∀ T, T∈xs→T∈features) :
      xs.all out=xs.all (fun T => monomial T v) := by
    induction xs with
    | nil => rfl
    | cons T rest ih =>
      simp only [List.all_cons,hgate T (hx T (by simp)),
        ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))]
  refine ⟨factors,hb,hmembers,?_⟩
  rw [hlist factors hmembers,← productOfMonomials,product_flatten,he]

end ATG.MonomialComposition
#print axioms ATG.MonomialComposition.checked_gate_composition
#print axioms ATG.MonomialComposition.product_union
#print axioms ATG.MonomialComposition.monomial_cover
#print axioms ATG.MonomialComposition.explicit_feature_composition
#print axioms ATG.MonomialComposition.andGate_exact
#print axioms ATG.MonomialComposition.gate_feature_agreement
