import EncodingCount

namespace ATG.AffineOneHot

open ATG.EncodingCount

abbrev Vec (m : Nat) := Fin m → Bool

def vecXor {m : Nat} (x y : Vec m) : Vec m := fun j => x j ^^ y j

def vecTriple {m : Nat} (x y z : Vec m) : Vec m :=
  vecXor (vecXor x y) z

def xorSum {A : Type} (f : A→Bool) : List A → Bool
  | [] => false
  | a::xs => f a ^^ xorSum f xs

theorem xor_interchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem xorSum_add {A : Type} (f g : A→Bool) (xs : List A) :
    xorSum (fun a => f a ^^ g a) xs = (xorSum f xs ^^ xorSum g xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [xorSum, ih]
    exact xor_interchange _ _ _ _

theorem and_distributes (x y z : Bool) :
    ((x ^^ y) && z) = ((x && z) ^^ (y && z)) := by
  cases x <;> cases y <;> cases z <;> decide

/-- Explicit GF(2) matrix-vector product, with no assumed linearity. -/
def linear {k m : Nat} (basis : Fin k→Vec m) (coeff : Vec k) : Vec m :=
  fun j => xorSum (fun i => coeff i && basis i j) (List.finRange k)

def affine {k m : Nat} (offset : Vec m) (basis : Fin k→Vec m)
    (coeff : Vec k) : Vec m := vecXor offset (linear basis coeff)

theorem linear_add {k m : Nat} (basis : Fin k→Vec m) (x y : Vec k) :
    linear basis (vecXor x y) = vecXor (linear basis x) (linear basis y) := by
  funext j
  unfold linear vecXor
  simp only [and_distributes]
  exact xorSum_add _ _ _

theorem affine_bool_three (o x y z : Bool) :
    (o ^^ ((x ^^ y) ^^ z)) = (((o ^^ x) ^^ (o ^^ y)) ^^ (o ^^ z)) := by
  cases o <;> cases x <;> cases y <;> cases z <;> decide

/-- Odd-XOR closure of the actual affine matrix image. -/
theorem affine_triple {k m : Nat} (o : Vec m) (basis : Fin k→Vec m)
    (x y z : Vec k) :
    affine o basis (vecTriple x y z) =
      vecTriple (affine o basis x) (affine o basis y) (affine o basis z) := by
  unfold affine vecTriple
  rw [linear_add,linear_add]
  funext j
  exact affine_bool_three _ _ _ _

def unit {m : Nat} (i : Fin m) : Vec m := fun j => decide (j=i)

def oneHot {m : Nat} (v : Vec m) : Prop := ∃ i, v=unit i

/-- On two distinct axes, the XOR of three different unit vectors is
already 1 on both axes; thus it is not any legal one-hot vector. -/
theorem three_units_not_onehot {m : Nat} (a b c : Fin m)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ¬oneHot (vecTriple (unit a) (unit b) (unit c)) := by
  rintro ⟨j,hj⟩
  have h1 := congrFun hj a
  have h2 := congrFun hj b
  simp [vecTriple,vecXor,unit,hab,hac,hbc,Ne.symm hab] at h1 h2
  exact hab (h1.trans h2.symm)

/-- A legal actual affine image cannot contain three distinct one-hot
labels: the explicit coefficient triple realizes the forbidden XOR. -/
theorem affine_three_labels_impossible {k m : Nat} (o : Vec m)
    (basis : Fin k→Vec m)
    (legal : ∀ x, oneHot (affine o basis x))
    (a b c : Fin m) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (xa xb xc : Vec k)
    (ha : affine o basis xa = unit a)
    (hb : affine o basis xb = unit b)
    (hc : affine o basis xc = unit c) :
    False := by
  have h := legal (vecTriple xa xb xc)
  rw [affine_triple,ha,hb,hc] at h
  exact three_units_not_onehot a b c hab hac hbc h

/-- A distinct list of possible labels must have at most two entries. -/
theorem affine_label_bound {k m : Nat} (o : Vec m)
    (basis : Fin k→Vec m)
    (legal : ∀ x, oneHot (affine o basis x))
    (labels : List (Fin m)) (nd : labels.Nodup)
    (witness : ∀ a, a∈labels → ∃ x, affine o basis x = unit a) :
    labels.length ≤ 2 := by
  cases labels with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => simp
    | cons b tail =>
      cases tail with
      | nil => simp
      | cons c tail =>
        exfalso
        obtain ⟨hna,hnd⟩ := List.nodup_cons.mp nd
        obtain ⟨hnb,_⟩ := List.nodup_cons.mp hnd
        have hab : a≠b := by intro h; apply hna; simp [h]
        have hac : a≠c := by intro h; apply hna; simp [h]
        have hbc : b≠c := by intro h; apply hnb; simp [h]
        obtain ⟨xa,ha⟩ := witness a (by simp)
        obtain ⟨xb,hb⟩ := witness b (by simp)
        obtain ⟨xc,hc⟩ := witness c (by simp)
        exact affine_three_labels_impossible o basis legal a b c hab hac hbc xa xb xc ha hb hc

/-- Coordinate restriction of an actual affine chart remains an actual
affine chart of the projected offset and basis. -/
theorem affine_projection {k m q : Nat} (o : Vec m)
    (basis : Fin k→Vec m) (p : Fin q→Fin m) (x : Vec k) :
    (fun j => affine o basis x (p j)) =
      affine (fun j => o (p j)) (fun i j => basis i (p j)) x := by rfl

/-- Restriction of the one-hot result to a particular projected
field of a configuration chart. -/
theorem projected_label_bound {k m q : Nat} (o : Vec m)
    (basis : Fin k→Vec m) (p : Fin q→Fin m)
    (legal : ∀ x, oneHot (fun j => affine o basis x (p j)))
    (labels : List (Fin q)) (nd : labels.Nodup)
    (witness : ∀ a, a∈labels → ∃ x, (fun j => affine o basis x (p j))=unit a) :
    labels.length≤2 := by
  have hl : ∀ x, oneHot (affine (fun j => o (p j)) (fun i j => basis i (p j)) x) := by
    intro x
    rw [← affine_projection o basis p x]
    exact legal x
  exact affine_label_bound (fun j => o (p j)) (fun i j => basis i (p j))
    hl labels nd (fun a ha => by
      obtain ⟨x,hx⟩ := witness a ha
      exact ⟨x,(affine_projection o basis p x).symm.trans hx⟩)

/-- Cartesian label tuples. Each choice is an actual finite list. -/
def tuples {A : Type} : List (List A) → List (List A)
  | [] => [[]]
  | choices::rest => choices.flatMap (fun a => (tuples rest).map (fun t => a::t))

def productCount {A : Type} : List (List A) → Nat
  | [] => 1
  | choices::rest => choices.length*productCount rest

theorem constant_sum {A : Type} (xs : List A) (f : A→Nat)
    (c : Nat) (h : ∀ a, a∈xs → f a=c) :
    (xs.map f).sum = xs.length*c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [h a (by simp),ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    omega

theorem tuples_count {A : Type} (fields : List (List A)) :
    (tuples fields).length = productCount fields := by
  induction fields with
  | nil => rfl
  | cons choices rest ih =>
    rw [tuples,List.length_flatMap,productCount]
    apply constant_sum
    intro a ha
    rw [List.length_map,ih]

def legalTuple {A : Type} : List (List A) → List A → Prop
  | [], [] => True
  | f::fs, a::as => a∈f ∧ legalTuple fs as
  | _, _ => False

theorem tuples_complete {A : Type} (fields : List (List A)) (t : List A)
    (h : legalTuple fields t) : t∈tuples fields := by
  induction fields generalizing t with
  | nil => cases t <;> simp_all [legalTuple,tuples]
  | cons f fs ih =>
    cases t with
    | nil => simp [legalTuple] at h
    | cons a as =>
      obtain ⟨ha,hs⟩ := h
      apply List.mem_flatMap.mpr
      exact ⟨a,ha,List.mem_map.mpr ⟨as,ih as hs,rfl⟩⟩

theorem two_per_field {A : Type} (fields : List (List A))
    (h : ∀ f, f∈fields → f.length≤2) :
    productCount fields ≤ 2^fields.length := by
  induction fields with
  | nil => simp [productCount]
  | cons f fs ih =>
    rw [productCount,List.length_cons,Nat.pow_succ,Nat.mul_comm (2^fs.length) 2]
    exact Nat.mul_le_mul (h f (by simp))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- Every explicitly distinct observed label tuple in a family of d
two-label factors costs one of at most 2^d slots. -/
theorem observed_tuple_bound {A : Type} [DecidableEq A]
    (fields : List (List A)) (observed : List (List A))
    (nd : observed.Nodup) (two : ∀ f, f∈fields → f.length≤2)
    (actual : ∀ t, t∈observed → legalTuple fields t) :
    observed.length ≤ 2^fields.length := by
  have h := length_le_subset observed (tuples fields) nd
    (fun t ht => tuples_complete fields t (actual t ht))
  rw [tuples_count] at h
  exact Nat.le_trans h (two_per_field fields two)

theorem sum_upper {A : Type} (xs : List A) (f : A→Nat) (cap : Nat)
    (h : ∀ a, a∈xs → f a≤cap) :
    (xs.map f).sum ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Finite tuple-cover lower bound in cross-multiplied form:
J distinct actually covered tuples require at least J/2^d
charts with d two-label fields. Overlap between charts is allowed. -/
theorem chart_cover_bound {A : Type} [DecidableEq A]
    (d : Nat) (charts : List (List (List A))) (observed : List (List A))
    (nd : observed.Nodup)
    (chartFields : ∀ c, c∈charts → c.length=d ∧
      ∀ f, f∈c → f.length≤2)
    (cover : ∀ t, t∈observed → ∃ c, c∈charts ∧ legalTuple c t) :
    observed.length ≤ charts.length*2^d := by
  have hsub : ∀ t, t∈observed → t∈charts.flatMap tuples := by
    intro t ht
    obtain ⟨c,hc,hl⟩ := cover t ht
    exact List.mem_flatMap.mpr ⟨c,hc,tuples_complete c t hl⟩
  have h := length_le_subset observed (charts.flatMap tuples) nd hsub
  rw [List.length_flatMap] at h
  apply Nat.le_trans h
  apply sum_upper
  intro c hc
  obtain ⟨hd,hf⟩ := chartFields c hc
  rw [tuples_count,←hd]
  exact two_per_field c hf

end ATG.AffineOneHot
#print axioms ATG.AffineOneHot.projected_label_bound
#print axioms ATG.AffineOneHot.chart_cover_bound
#print axioms ATG.AffineOneHot.affine_label_bound
#print axioms ATG.AffineOneHot.observed_tuple_bound
