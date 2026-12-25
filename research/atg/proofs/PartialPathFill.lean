import Std

namespace ATG.PartialPathFill

variable {A : Type} [DecidableEq A]

/-- Partial path placements in one layer. A present entry fixes the
vertex of a particular named path; none means not yet placed. -/
def holes : List (Option A) → Nat
  | [] => 0
  | some _ :: xs => holes xs
  | none :: xs => 1 + holes xs

def fixed : List (Option A) → List A
  | [] => []
  | some a :: xs => a :: fixed xs
  | none :: xs => fixed xs

theorem fixed_and_holes (xs : List (Option A)) :
    (fixed xs).length + holes xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons h t ih => cases h <;> simp [fixed, holes] <;> omega

/-- Erase all fixed vertices from the available vertices. -/
def removeAll : List A → List A → List A
  | [], avail => avail
  | a::rest, avail => removeAll rest (avail.erase a)

theorem removeAll_spec (used avail : List A) (nd : avail.Nodup) :
    (removeAll used avail).Nodup ∧
    (∀ a, a ∈ removeAll used avail ↔ a ∈ avail ∧ a ∉ used) := by
  induction used generalizing avail with
  | nil => simp [removeAll, nd]
  | cons h t ih =>
    have hx := ih (avail.erase h) (nd.erase h)
    refine ⟨hx.1, ?_⟩
    intro a
    rw [removeAll, hx.2, nd.mem_erase_iff, List.mem_cons]
    constructor
    · rintro ⟨⟨hne, hm⟩, hnot⟩
      exact ⟨hm, fun h => h.elim hne hnot⟩
    · rintro ⟨hm, hn⟩
      exact ⟨⟨fun h => hn (Or.inl h), hm⟩, fun h => hn (Or.inr h)⟩

theorem removeAll_length (used avail : List A) (nd : used.Nodup)
    (sub : ∀ a, a ∈ used → a ∈ avail) :
    (removeAll used avail).length = avail.length - used.length := by
  induction used generalizing avail with
  | nil => simp [removeAll]
  | cons h t ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    have hh := sub h (by simp)
    have hsub : ∀ a, a ∈ t → a ∈ avail.erase h := by
      intro a ha
      apply (List.mem_erase_of_ne _).mpr
      · exact sub a (List.mem_cons_of_mem h ha)
      · intro heq; exact hn (heq ▸ ha)
    rw [removeAll, ih _ ht hsub, List.length_erase_of_mem hh]
    simp only [List.length_cons]
    omega

/-- Concrete enumeration: fill open placements one at a time with
currently unused vertices, removing the choice before the next hole. -/
def fill : List (Option A) → List A → List (List A)
  | [], _ => [[]]
  | some a::xs, avail => (fill xs avail).map (fun t => a::t)
  | none::xs, avail => avail.flatMap (fun a =>
      (fill xs (avail.erase a)).map (fun t => a::t))

/-- A filling remembers the fixed positions in the same order. -/
def respects : List (Option A) → List A → Prop
  | [], [] => True
  | some a::xs, b::ys => a=b ∧ respects xs ys
  | none::xs, _::ys => respects xs ys
  | _, _ => False

theorem fill_sound (xs : List (Option A)) (avail : List A)
    (fixedNd : (fixed xs).Nodup) (availNd : avail.Nodup)
    (disjoint : ∀ a, a ∈ fixed xs → a ∉ avail)
    (out : List A) (hm : out ∈ fill xs avail) :
    respects xs out ∧ out.length = xs.length ∧ out.Nodup ∧
      (∀ a, a ∈ out → a ∈ fixed xs ∨ a ∈ avail) := by
  induction xs generalizing avail out with
  | nil =>
    simp [fill] at hm
    subst out
    simp [respects]
  | cons h xs ih =>
    cases h with
    | some a =>
      obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp hm
      have ⟨hna,hnd⟩ := List.nodup_cons.mp fixedNd
      have had : a ∉ avail := disjoint a (by simp [fixed])
      have hdis : ∀ x, x ∈ fixed xs → x ∉ avail :=
        fun x hx => disjoint x (by simp [fixed,hx])
      obtain ⟨he,hl,hn,hs⟩ := ih avail hnd availNd hdis tail ht
      refine ⟨⟨rfl,he⟩, by simp [hl], List.nodup_cons.mpr ⟨?_,hn⟩, ?_⟩
      · intro ha
        exact (hs a ha).elim hna had
      · intro b hb
        rcases List.mem_cons.mp hb with hb|hb
        · exact Or.inl (by simp [fixed,hb])
        · exact (hs b hb).imp (List.mem_cons_of_mem a) id
    | none =>
      obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp hm
      obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp ht
      have hdis : ∀ x, x ∈ fixed xs → x ∉ avail.erase a := by
        intro x hx he
        exact disjoint x hx (List.mem_of_mem_erase he)
      obtain ⟨he,hl,hn,hs⟩ := ih (avail.erase a) fixedNd (availNd.erase a) hdis tail htail
      refine ⟨he, by simp [hl], List.nodup_cons.mpr ⟨?_,hn⟩, ?_⟩
      · intro hm
        rcases hs a hm with hf|hf
        · exact disjoint a hf ha
        · exact availNd.not_mem_erase hf
      · intro x hx
        rcases List.mem_cons.mp hx with hx|hx
        · exact Or.inr (hx ▸ ha)
        · exact (hs x hx).imp id List.mem_of_mem_erase

/-- Every different branch has a different first filled value. -/
theorem flatMap_cons_nodup (avail : List A) (tails : A → List (List A))
    (nd : avail.Nodup) (localNd : ∀ a, a ∈ avail → (tails a).Nodup) :
    (avail.flatMap (fun a => (tails a).map (fun t => a::t))).Nodup := by
  induction avail with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hd (fun b hb => localNd b (List.mem_cons_of_mem a hb)), ?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      apply (List.nodup_iff_pairwise_ne.mp (localNd a (by simp))).imp
      intro x y h he
      exact h (List.cons.inj he).2
    · intro x hx y hy he
      obtain ⟨tx,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨ty,_,rfl⟩ := List.mem_map.mp hy
      exact hn ((List.cons.inj he).1 ▸ hb)

theorem fill_nodup (xs : List (Option A)) (avail : List A)
    (nd : avail.Nodup) : (fill xs avail).Nodup := by
  induction xs generalizing avail with
  | nil => simp [fill]
  | cons h xs ih =>
    cases h with
    | some a =>
      rw [fill, List.nodup_iff_pairwise_ne, List.pairwise_map]
      apply (List.nodup_iff_pairwise_ne.mp (ih avail nd)).imp
      intro x y h he
      exact h (List.cons.inj he).2
    | none =>
      rw [fill]
      exact flatMap_cons_nodup avail (fun a => fill xs (avail.erase a))
        nd (fun a _ => ih (avail.erase a) (nd.erase a))

/-- Falling factorial, a product of decreasing choices. -/
def fall (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => n * fall (n-1) k

theorem sum_constant {T : Type} (xs : List T) (f : T → Nat)
    (c : Nat) (h : ∀ a, a ∈ xs → f a=c) :
    (xs.map f).sum = xs.length*c := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [h a (by simp), ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    omega

theorem fill_count (xs : List (Option A)) (avail : List A) :
    (fill xs avail).length = fall avail.length (holes xs) := by
  induction xs generalizing avail with
  | nil => rfl
  | cons h xs ih =>
    cases h with
    | some a =>
      simp only [fill, holes, List.length_map, ih]
    | none =>
      rw [fill, List.length_flatMap, holes, Nat.add_comm, fall]
      apply sum_constant
      intro a ha
      rw [List.length_map, ih, List.length_erase_of_mem ha]

theorem fall_lower (n k slack : Nat) (h : k+slack ≤ n) :
    slack^k ≤ fall n k := by
  induction k generalizing n with
  | zero => simp [fall]
  | succ k ih =>
    rw [fall, Nat.pow_succ]
    have hh := ih (n-1) (by omega)
    rw [Nat.mul_comm (slack^k) slack]
    exact Nat.mul_le_mul (by omega) hh

/-- In one layer containing ell vertices and p partially placed paths,
every hole can be filled with distinct vertices; all enumerated outputs
extend the placement and are distinct. The exact size is a falling
factorial, hence at least (ell-p)^holes. -/
theorem row_completion (vertices : List A) (slots : List (Option A))
    (nd : vertices.Nodup) (fd : (fixed slots).Nodup)
    (sub : ∀ a, a ∈ fixed slots → a ∈ vertices)
    (size : slots.length ≤ vertices.length) :
    let result := fill slots (removeAll (fixed slots) vertices)
    result.Nodup ∧
    (∀ t, t ∈ result → respects slots t ∧ t.Nodup ∧
      (∀ a, a ∈ t → a ∈ vertices)) ∧
    result.length = fall (vertices.length-(fixed slots).length) (holes slots) ∧
    (vertices.length-slots.length)^(holes slots) ≤ result.length := by
  dsimp
  obtain ⟨hn,hs⟩ := removeAll_spec (fixed slots) vertices nd
  have hl := removeAll_length (fixed slots) vertices fd sub
  have hdis : ∀ a, a ∈ fixed slots → a ∉ removeAll (fixed slots) vertices :=
    fun a hf hm => (hs a).mp hm |>.2 hf
  refine ⟨fill_nodup _ _ hn, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨he,_,hnd,hm⟩ := fill_sound slots _ fd hn hdis t ht
    exact ⟨he,hnd,fun a ha => (hm a ha).elim (sub a) (fun h => ((hs a).mp h).1)⟩
  · rw [fill_count, hl]
  · rw [fill_count, hl]
    have hf := fixed_and_holes slots
    exact fall_lower _ _ _ (by omega)

/-- Independent choices of each layer form concrete distinct tables. -/
def tables : List (List (List A)) → List (List (List A))
  | [] => [[]]
  | rowChoices::later =>
    rowChoices.flatMap (fun row => (tables later).map (fun t => row::t))

def choiceProduct : List (List (List A)) → Nat
  | [] => 1
  | rowChoices::later => rowChoices.length * choiceProduct later

theorem tables_count (choices : List (List (List A))) :
    (tables choices).length = choiceProduct choices := by
  induction choices with
  | nil => rfl
  | cons row later ih =>
    rw [tables, List.length_flatMap, choiceProduct]
    apply sum_constant
    intro a ha
    rw [List.length_map, ih]

theorem tables_nodup (choices : List (List (List A)))
    (h : ∀ rows, rows ∈ choices → rows.Nodup) :
    (tables choices).Nodup := by
  induction choices with
  | nil => simp [tables]
  | cons row later ih =>
    rw [tables]
    exact flatMap_cons_nodup row (fun _ => tables later)
      (h row (by simp)) (fun _ _ => ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- If each layer has a list of admissible placements with a bound
slack^h for its h missing vertices, the table family has the product
bound slack^(sum h). -/
theorem tables_product_bound (layers : List (List (List A) × Nat))
    (slack : Nat)
    (h : ∀ row, row ∈ layers → slack^row.2 ≤ row.1.length) :
    slack^((layers.map Prod.snd).sum) ≤ (tables (layers.map Prod.fst)).length := by
  rw [tables_count]
  induction layers with
  | nil => simp [choiceProduct]
  | cons row rest ih =>
    simp only [List.map_cons, List.sum_cons, choiceProduct, Nat.pow_add]
    exact Nat.mul_le_mul (h row (by simp))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- Concrete adjacent-layer matching on the distinguished paths.
Equal row length and vertex distinctness yield nonconflicting edges:
both projections of the zipped graph are duplicate-free. -/
theorem zipping_partial_matching (left right : List A)
    (size : left.length = right.length)
    (hl : left.Nodup) (hr : right.Nodup) :
    (left.zip right).length = left.length ∧
      ((left.zip right).map Prod.fst).Nodup ∧
      ((left.zip right).map Prod.snd).Nodup := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_zip, size, Nat.min_self]
  · rw [List.map_fst_zip (Nat.le_of_eq size)]
    exact hl
  · rw [List.map_snd_zip (Nat.le_of_eq size.symm)]
    exact hr

/-- Residual bijections can be counted by placing all remaining right
vertices in the fixed order of remaining left vertices. -/
def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

theorem fall_diag (n : Nat) : fall n n = factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fall, Nat.add_sub_cancel, factorial, ih]

theorem empty_slots (n : Nat) :
    holes (List.replicate n (none : Option A)) = n ∧
    fixed (List.replicate n (none : Option A)) = [] := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp [List.replicate_succ, holes, fixed, ih.1, ih.2, Nat.add_comm]

theorem residual_permutations (right : List A) (hr : right.Nodup) :
    let perms := fill (List.replicate right.length (none : Option A)) right
    perms.Nodup ∧ perms.length = factorial right.length ∧
    (∀ t, t ∈ perms → t.length = right.length ∧ t.Nodup ∧
      (∀ a, a ∈ t → a ∈ right)) := by
  dsimp
  have he := empty_slots (A := A) right.length
  refine ⟨fill_nodup _ _ hr, ?_, ?_⟩
  · rw [fill_count, he.1, fall_diag]
  · intro t ht
    have hfd : (fixed (List.replicate right.length (none : Option A))).Nodup := by
      rw [he.2]; simp
    have hdis : ∀ a, a ∈ fixed (List.replicate right.length (none : Option A)) →
        a ∉ right := by rw [he.2]; simp
    obtain ⟨_, hl, hnd, hs⟩ := fill_sound _ right hfd hr hdis t ht
    refine ⟨by simpa using hl, hnd, ?_⟩
    intro a ha
    have hx := hs a ha
    rw [he.2] at hx
    simpa using hx

end ATG.PartialPathFill
#print axioms ATG.PartialPathFill.residual_permutations
#print axioms ATG.PartialPathFill.tables_product_bound
#print axioms ATG.PartialPathFill.zipping_partial_matching
#print axioms ATG.PartialPathFill.row_completion
