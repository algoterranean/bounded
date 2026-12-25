import AffineOneHot

namespace ATG.SliceIncidence
open ATG.EncodingCount ATG.AffineOneHot

def sumOver {T : Type} (xs : List T) (f : T→Nat) : Nat :=
  (xs.map f).sum

theorem sumOver_add {T : Type} (xs : List T) (f g : T→Nat) :
    sumOver xs (fun x => f x+g x) = sumOver xs f+sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver,List.map_cons,List.sum_cons] at *
    omega

theorem sumOver_zero {T : Type} (xs : List T) : sumOver xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOver] at *; omega

/-- Exact double summation by finite list induction. -/
theorem sums_commute {A B : Type} (xs : List A) (ys : List B) (f : A→B→Nat) :
    sumOver xs (fun x => sumOver ys (f x)) =
      sumOver ys (fun y => sumOver xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = sumOver ys (fun _ => 0)
    exact (sumOver_zero ys).symm
  | cons x xs ih =>
    change sumOver ys (f x)+sumOver xs (fun a => sumOver ys (f a)) =
      sumOver ys (fun y => f x y+sumOver xs (fun a => f a y))
    rw [sumOver_add,ih]

theorem count_filter_sum {T : Type} (xs : List T) (p : T→Bool) :
    (xs.filter p).length = sumOver xs (fun a => if p a then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter,h,sumOver] at * <;> omega

/-- Exact finite incidence double count, even if either list contains
repeated entries (each occurrence is counted independently). -/
theorem incidence_commute {A B : Type} (xs : List A) (ys : List B)
    (rel : A→B→Bool) :
    sumOver xs (fun x => (ys.filter (rel x)).length) =
      sumOver ys (fun y => (xs.filter (fun x => rel x y)).length) := by
  calc
    _ = sumOver xs (fun x => sumOver ys (fun y => if rel x y then 1 else 0)) := by
      congr 1
      funext x
      exact count_filter_sum ys (rel x)
    _ = sumOver ys (fun y => sumOver xs (fun x => if rel x y then 1 else 0)) :=
      sums_commute xs ys (fun x y => if rel x y then 1 else 0)
    _ = _ := by
      congr 1
      funext y
      exact (count_filter_sum xs (fun x => rel x y)).symm

theorem sum_lower {A : Type} (xs : List A) (f : A→Nat) (lower : Nat)
    (h : ∀ x, x∈xs → lower≤f x) :
    xs.length*lower≤sumOver xs f := by
  induction xs with
  | nil => simp [sumOver]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul,sumOver,List.map_cons,List.sum_cons] at *
    omega

/-- Every sample label needs lower chart incidences, whereas any
individual chart meets at most two different sample labels. -/
theorem slice_charge {A B : Type} [DecidableEq A]
    (labels : List A) (charts : List B) (support : B→List A)
    (nd : labels.Nodup) (L : Nat)
    (rowCap : ∀ c, c∈charts → (support c).length≤2)
    (eachSlice : ∀ a, a∈labels →
      L≤(charts.filter (fun c => decide (a∈support c))).length) :
    labels.length*L≤2*charts.length := by
  let rel : A→B→Bool := fun a c => decide (a∈support c)
  have hlow := sum_lower labels (fun a => (charts.filter (rel a)).length) L eachSlice
  rw [incidence_commute labels charts rel] at hlow
  have hcap : sumOver charts (fun c => (labels.filter (fun a => rel a c)).length)
      ≤ charts.length*2 := by
    apply sum_upper
    intro c hc
    have hnd : (labels.filter (fun a => rel a c)).Nodup :=
      nd.sublist List.filter_sublist
    have hsub : ∀ a, a∈labels.filter (fun a => rel a c) → a∈support c := by
      intro a ha
      exact of_decide_eq_true (List.mem_filter.mp ha).2
    exact Nat.le_trans (length_le_subset _ _ hnd hsub) (rowCap c hc)
  omega

/-- Ceiling of half the number of required incidences, represented in
natural numbers with exact arithmetic. -/
def ceilHalf (n : Nat) : Nat := (n+1)/2

theorem ceilHalf_le (n q : Nat) (h : n≤2*q) : ceilHalf n≤q := by
  unfold ceilHalf
  omega

/-- Recursively nested slice lower bound, with one chart necessary to
cover the empty-dimensional tuple. -/
def sliceLower {A : Type} : List (List A)→Nat
  | [] => 1
  | labels::rest => ceilHalf (labels.length*sliceLower rest)

def sliceCharts {A : Type} [DecidableEq A] (a : A)
    (charts : List (List (List A))) : List (List (List A)) :=
  (charts.filter (fun c => decide (a∈c.headD []))).map List.tail

/-- A full Cartesian slice has a cover by the tails of precisely the
charts meeting its first label, retaining repeated chart occurrences. -/
theorem slice_cover {A : Type} [DecidableEq A] (labels : List A)
    (rest : List (List A)) (charts : List (List (List A))) (a : A)
    (ha : a∈labels)
    (chartShape : ∀ c, c∈charts → c.length=(labels::rest).length ∧
      ∀ f, f∈c → f.length≤2)
    (cover : ∀ t, legalTuple (labels::rest) t →
      ∃ c, c∈charts ∧ legalTuple c t) :
    (∀ c, c∈sliceCharts a charts → c.length=rest.length ∧
      ∀ f, f∈c → f.length≤2) ∧
    (∀ t, legalTuple rest t → ∃ c, c∈sliceCharts a charts ∧ legalTuple c t) := by
  constructor
  · intro c hc
    obtain ⟨full,hfull,rfl⟩ := List.mem_map.mp hc
    have hm := (List.mem_filter.mp hfull).1
    have ⟨hlen,hcap⟩ := chartShape full hm
    cases full with
    | nil => simp at hlen
    | cons f fs =>
      simp only [List.length_cons] at hlen
      exact ⟨by simpa using hlen, fun g hg => hcap g (List.mem_cons_of_mem f hg)⟩
  · intro t ht
    obtain ⟨full,hfull,hl⟩ := cover (a::t) (by exact ⟨ha,ht⟩)
    cases full with
    | nil => simp [legalTuple] at hl
    | cons f fs =>
      obtain ⟨hf,htail⟩ := hl
      refine ⟨fs,?_,htail⟩
      apply List.mem_map.mpr
      exact ⟨f::fs,List.mem_filter.mpr ⟨hfull,by simpa using hf⟩,rfl⟩

/-- Recursive G431 incidence theorem for any finite number of factors.
Only full Cartesian coverage and ≤2 labels per field are assumed.
Charts may overlap and may contain spurious labels outside the sample. -/
theorem recursive_slice_bound {A : Type} [DecidableEq A]
    (sample : List (List A)) (charts : List (List (List A)))
    (sampleDistinct : ∀ f, f∈sample → f.Nodup)
    (chartShape : ∀ c, c∈charts → c.length=sample.length ∧
      ∀ f, f∈c → f.length≤2)
    (cover : ∀ t, legalTuple sample t → ∃ c, c∈charts ∧ legalTuple c t) :
    sliceLower sample≤charts.length := by
  induction sample generalizing charts with
  | nil =>
    obtain ⟨c,hc,_⟩ := cover [] (by trivial)
    have h := List.length_pos_iff.mpr (List.ne_nil_of_mem hc)
    simpa [sliceLower] using h
  | cons labels rest ih =>
    have hnd := sampleDistinct labels (by simp)
    have hrow : ∀ c, c∈charts → (c.headD []).length≤2 := by
      intro c hc
      obtain ⟨hlen,hcap⟩ := chartShape c hc
      cases c with
      | nil => simp
      | cons a as => exact hcap a (by simp)
    have hs : ∀ a, a∈labels → sliceLower rest≤
        (charts.filter (fun c => decide (a∈c.headD []))).length := by
      intro a ha
      obtain ⟨hshape,hcover⟩ := slice_cover labels rest charts a ha chartShape cover
      have h := ih (sliceCharts a charts)
        (fun f hf => sampleDistinct f (List.mem_cons_of_mem labels hf)) hshape hcover
      simpa [sliceCharts] using h
    have hinc := slice_charge labels charts (fun c => c.headD []) hnd
      (sliceLower rest) hrow hs
    exact ceilHalf_le _ _ hinc

/-- Numerical specialization: all 125 points of a 5×5×5 Cartesian
sample require at least 20 charts in such a cover. Distinctness of the
five labels per factor, not disjointness of charts, is the premise. -/
theorem five_cube_twenty {A : Type} [DecidableEq A]
    (X Y Z : List A) (charts : List (List (List A)))
    (hx : X.length=5) (hy : Y.length=5) (hz : Z.length=5)
    (nx : X.Nodup) (ny : Y.Nodup) (nz : Z.Nodup)
    (chartShape : ∀ c, c∈charts → c.length=3 ∧
      ∀ f, f∈c → f.length≤2)
    (cover : ∀ t, legalTuple [X,Y,Z] t → ∃ c, c∈charts ∧ legalTuple c t) :
    20≤charts.length := by
  have hd : ∀ f, f∈[X,Y,Z] → f.Nodup := by
    intro f hf
    simp at hf
    rcases hf with rfl|rfl|rfl
    · exact nx
    · exact ny
    · exact nz
  have h := recursive_slice_bound [X,Y,Z] charts hd chartShape cover
  simpa [sliceLower,ceilHalf,hx,hy,hz] using h

end ATG.SliceIncidence
#print axioms ATG.SliceIncidence.incidence_commute
#print axioms ATG.SliceIncidence.recursive_slice_bound
#print axioms ATG.SliceIncidence.five_cube_twenty
