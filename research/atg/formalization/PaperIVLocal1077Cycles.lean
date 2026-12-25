import PaperIVLocal1077Finite

/-! Actual arbitrary-length cyclic chains of binary homogeneous equations over
one common degree-two finite-field extension. A singular row may occur
anywhere (not only at the chosen closing edge). -/
namespace ATG.PaperIVLocal1077
open ATG.BilinearPath (Line)
variable {F E K : Type*} [Field F] [Field E] [Field K]

def mapMat (f : F →+* E) (m : Mat F) : Mat E :=
  ⟨f m.a,f m.b,f m.c,f m.d⟩

theorem map_det (f : F →+* E) (m : Mat F) : det (mapMat f m) = f (det m) := by
  simp [mapMat,det,map_mul,map_sub]

theorem map_identity (f : F →+* E) : mapMat f identity = identity := by
  simp [mapMat,identity]

theorem map_product (f : F →+* E) (m n : Mat F) :
    mapMat f (product m n) = product (mapMat f m) (mapMat f n) := by
  simp [mapMat,product,map_add,map_mul]

theorem map_transfer (f : F →+* E) (m : Mat F) :
    mapMat f (transfer m) = transfer (mapMat f m) := by
  simp [mapMat,transfer,map_neg]

theorem map_monodromy (f : F →+* E) (ms : List (Mat F)) :
    monodromy (ms.map (mapMat f)) = mapMat f (monodromy ms) := by
  induction ms with
  | nil => simp [monodromy,map_identity]
  | cons m ms ih => simp [monodromy,ih,map_transfer,map_product]

theorem rows_append (as bs : List (Mat K)) (x y : Line K) :
    Rows (as++bs) x y ↔ ∃ z, Rows as x z ∧ Rows bs z y := by
  induction as generalizing x with
  | nil => simp [Rows]
  | cons a as ih =>
    simp only [List.cons_append,Rows,ih]
    constructor
    · rintro ⟨t,ht,z,h1,h2⟩
      exact ⟨z,⟨t,ht,h1⟩,h2⟩
    · rintro ⟨z,⟨t,ht,h1⟩,h2⟩
      exact ⟨t,ht,z,h1,h2⟩

theorem singular_anywhere (ms : List (Mat K))
    (h : ∃ m∈ms, det m=0) : ∃ x, Rows ms x x := by
  obtain ⟨m,hm,hd⟩ := h
  obtain ⟨as,bs,rfl⟩ := List.append_of_mem hm
  obtain ⟨x,y,hrs,hclose⟩ := singular_cycle (bs++as) m hd
  obtain ⟨z,hb,ha⟩ := (rows_append bs as x y).mp hrs
  refine ⟨z,(rows_append as (m::bs) z z).mpr ⟨y,ha,?_⟩⟩
  exact ⟨x,hclose,hb⟩

theorem regular_cycle_extension [Fintype F] [Fintype E] [Algebra F E]
    (hc : Fintype.card E=Fintype.card F^2)
    (ms : List (Mat F)) (m : Mat F)
    (h : ∀ r∈ms++[m], det r≠0) :
    ∃ x, Rows ((ms++[m]).map (mapMat (algebraMap F E))) x x := by
  let f := algebraMap F E
  let n := monodromy (ms++[m])
  have hmapped : ms.map (mapMat f)++[mapMat f m]=(ms++[m]).map (mapMat f) := by simp
  have hreg : ∀ r∈ms.map (mapMat f) ++ [mapMat f m], det r≠0 := by
    intro r hr
    rw [hmapped] at hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    rw [map_det]
    exact (map_ne_zero f).mpr (h q hq)
  have hr : (monodromy (ms.map (mapMat f)++[mapMat f m])).c ≠ 0 →
      ∃ r : E, (monodromy (ms.map (mapMat f)++[mapMat f m])).c*r^2
        + ((monodromy (ms.map (mapMat f)++[mapMat f m])).d-
          (monodromy (ms.map (mapMat f)++[mapMat f m])).a)*r
        -(monodromy (ms.map (mapMat f)++[mapMat f m])).b=0 := by
    rw [hmapped,map_monodromy]
    change f n.c ≠ 0 → ∃ r : E, f n.c*r^2+(f n.d-f n.a)*r-f n.b=0
    intro hcn
    have hcn' : n.c≠0 := fun hz => hcn (by simp [hz])
    obtain ⟨r,hr⟩ := quadratic_root hc n.c (n.d-n.a) (-n.b) hcn'
    exact ⟨r,by simpa [map_sub,map_neg,sub_eq_add_neg] using hr⟩
  obtain ⟨x,y,hpath,hclose⟩ := nonsingular_cycle (ms.map (mapMat f)) (mapMat f m) hreg hr
  refine ⟨x,?_⟩
  rw [List.map_append,List.map_cons,List.map_nil]
  exact (rows_append _ _ x x).mpr ⟨y,hpath,⟨x,hclose,rfl⟩⟩

/-- Actual projective cycle over one common quadratic extension. All base
coefficients are mapped through the same given field embedding. -/
theorem any_cycle_extension [Fintype F] [Fintype E] [Algebra F E]
    (hc : Fintype.card E=Fintype.card F^2)
    (ms : List (Mat F)) :
    ∃ x, Rows (ms.map (mapMat (algebraMap F E))) x x := by
  classical
  by_cases hs : ∃ m∈ms, det m=0
  · obtain ⟨m,hm,hd⟩ := hs
    exact singular_anywhere _ ⟨mapMat (algebraMap F E) m,List.mem_map.mpr ⟨m,hm,rfl⟩,
      by simp [map_det,hd]⟩
  · have hr : ∀ m∈ms,det m≠0 := fun m hm hd => hs ⟨m,hm,hd⟩
    rcases List.eq_nil_or_concat ms with hem | ⟨as,m,hem⟩
    · subst ms; exact ⟨⟨1,0,Or.inl one_ne_zero⟩,rfl⟩
    · rw [hem,List.concat_eq_append] at hr ⊢
      exact regular_cycle_extension hc as m hr

#print axioms map_det
#print axioms map_identity
#print axioms map_product
#print axioms map_transfer
#print axioms map_monodromy
#print axioms rows_append
#print axioms singular_anywhere
#print axioms regular_cycle_extension
#print axioms any_cycle_extension
end ATG.PaperIVLocal1077
