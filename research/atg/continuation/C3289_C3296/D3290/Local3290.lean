import Std
namespace D3290
def px : List Bool → Bool
| [] => false
| a::as => a ^^ px as
theorem px_append (a b : List Bool) : px (a++b) = (px a ^^ px b) := by
  induction a with
  | nil => simp [px]
  | cons a as ih =>
    simp only [List.cons_append, px, ih]
    cases a <;> cases px as <;> cases px b <;> rfl
theorem zero_terms {I : Type} [DecidableEq I] (i0 : I) (xs : List I) (h : i0 ∉ xs)
    (a:I→Bool) : px (xs.map fun i => (i==i0) && a i) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    simp [px, Ne.symm h.1, ih h.2]
theorem singleton_dual {I : Type} [DecidableEq I] (i0 : I) (pre post : List I)
    (hp : i0 ∉ pre) (hq : i0 ∉ post) (a : I→Bool) :
    px ((pre++[i0]++post).map fun i => (i==i0) && a i) = a i0 := by
  simp [List.map_append, px_append, zero_terms i0 pre hp a, zero_terms i0 post hq a, px]
theorem px_distrib (b:Bool) (ls:List Bool) : px (ls.map (fun a=>b&&a)) = (b&&px ls) := by
  cases b
  · induction ls <;> simp_all [px]
  · simp
#print axioms px_append
#print axioms zero_terms
#print axioms singleton_dual
#print axioms px_distrib
end D3290

namespace D3290
theorem px_xor_map {I : Type} (xs : List I) (a b:I→Bool) :
    px (xs.map fun i=>a i ^^ b i) = (px (xs.map a) ^^ px (xs.map b)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, px, ih]
    cases a i <;> cases b i <;> cases px (xs.map a) <;> cases px (xs.map b) <;> rfl
theorem px_swap {I J : Type} (is : List I) (js : List J) (a:I→J→Bool) :
    px (is.map fun i=>px (js.map (a i))) =
    px (js.map fun j=>px (is.map fun i=>a i j)) := by
  induction is with
  | nil =>
    induction js <;> simp_all [px]
  | cons i is ih =>
    simp only [List.map_cons, px, ih]
    rw [← px_xor_map]
theorem px_distrib_map {I : Type} (xs:List I) (b:Bool) (f:I→Bool) :
    px (xs.map fun i=>b&&f i) = (b&&px (xs.map f)) := by
  simpa only [List.map_map, Function.comp_def] using px_distrib b (xs.map f)
theorem select_outer {I J : Type} [DecidableEq I]
    (i0:I) (pre post:List I) (js:List J) (hp:i0∉pre) (hq:i0∉post)
    (d:J→Bool) (p:I→J→Bool) (h:I→Bool)
    (dual:∀ i, px (js.map fun j=>d j&&p i j) = (i==i0)) :
    px (js.map fun j=>d j && px ((pre++[i0]++post).map fun i=>p i j && h i))
      = h i0 := by
  let is := pre++[i0]++post
  calc
    _ = px (js.map fun j=>px (is.map fun i=>(d j&&p i j)&&h i)) := by
      congr 1
      apply List.map_congr_left
      intro j _
      rw [← px_distrib_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [Bool.and_assoc]
    _ = px (is.map fun i=>px (js.map fun j=>(d j&&p i j)&&h i)) := px_swap js is _
    _ = px (is.map fun i=>(i==i0)&&h i) := by
      congr 1
      apply List.map_congr_left
      intro i _
      calc
        _ = (h i&&px (js.map fun j=>d j&&p i j)) := by
          rw [← px_distrib_map]
          congr 1
          apply List.map_congr_left
          intro j _
          simp [Bool.and_comm]
        _ = _ := by rw [dual]; exact Bool.and_comm _ _
    _ = _ := singleton_dual i0 pre post hp hq h
#print axioms px_xor_map
#print axioms px_swap
#print axioms select_outer
end D3290

namespace D3290
theorem actual_projected_cp {I J : Type} [DecidableEq I]
    (i0:I) (pre post:List I) (js:List J) (hp:i0∉pre) (hq:i0∉post)
    (d:J→Bool) (p:I→J→Bool) (h:I→Bool) (anchor:J→Bool) (T:Bool)
    (dual:∀ i, px (js.map fun j=>d j&&p i j) = (i==i0))
    (pin:px (js.map fun j=>d j&&anchor j)=true)
    (valid:∀ j, px ((pre++[i0]++post).map fun i=>p i j&&h i) = (anchor j&&T)) :
    h i0 = T := by
  rw [← select_outer i0 pre post js hp hq d p h dual]
  calc
    _ = px (js.map fun j=>T&&(d j&&anchor j)) := by
      congr 1
      apply List.map_congr_left
      intro j _
      rw [valid]
      cases d j <;> cases anchor j <;> cases T <;> rfl
    _ = _ := by rw [px_distrib_map, pin]; simp
#print axioms actual_projected_cp
end D3290
