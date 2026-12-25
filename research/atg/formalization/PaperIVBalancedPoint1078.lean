import PaperIVBalanced1078
namespace ATG.PaperIVBalanced1078
open PaperIVBalanced1077 SparsePLSPoint
variable {n m : Nat}
def fiber (R : System (Fin n) m) (os : List (Copy R)) (a : Fin n) :
    List (Var R) :=
  (os.filter (fun o=>decide (o.val.2=a))).map Sum.inr

def eqEdges (R : System (Fin n) m) (roots : List (Fin n)) (os : List (Copy R)) :
    List (Var R × Var R) :=
  roots.flatMap (fun a=>links (.inl a) (fiber R os a))

theorem mem_fiber_iff (R : System (Fin n) m) (os : List (Copy R)) (a : Fin n)
    (o : Copy R) : Sum.inr o∈fiber R os a ↔ o∈os ∧ o.val.2=a := by
  simp [fiber]

theorem fiber_origin (R : System (Fin n) m) (os : List (Copy R)) (a : Fin n)
    (v : Var R) (h : v∈fiber R os a) : origin v=a := by
  cases v with
  | inl v => simp [fiber] at h
  | inr o => exact ((mem_fiber_iff R os a o).mp h).2

theorem eq_edge_origin (R : System (Fin n) m) (roots : List (Fin n)) (os : List (Copy R))
    (e : Var R×Var R) (h : e∈eqEdges R roots os) :
    origin e.1=origin e.2 := by
  obtain ⟨a,ha,he⟩:=List.mem_flatMap.mp h
  obtain ⟨h1,h2⟩:=links_vertices (.inl a) (fiber R os a) e he
  have hh (v : Var R) (hv : v∈Sum.inl a::fiber R os a) :
      origin v=a := by
    rcases List.mem_cons.mp hv with rfl|hv
    · rfl
    · exact fiber_origin R os a v hv
  exact (hh _ h1).trans (hh _ h2).symm


theorem coherence (R : System (Fin n) m) (roots : List (Fin n)) (os : List (Copy R))
    (hr : ∀ a,a∈roots) (ho : ∀ o,o∈os) (z : Var R→Bool)
    (h : ∀ e∈eqEdges R roots os,addF (sq (z e.1)) (sq (z e.2))=false) :
    z=pull (project z) := by
  funext v
  cases v with
  | inl a => rfl
  | inr o =>
    let a:=o.val.2
    have hlocal : ∀ e∈links (Sum.inl a) (fiber R os a),z e.1=z e.2 := by
      intro e he
      apply (same_anchor _ _).mp
      exact h e (List.mem_flatMap.mpr ⟨a,hr a,he⟩)
    exact links_coherent z (.inl a) (fiber R os a) hlocal (.inr o)
      ((mem_fiber_iff R os a o).mpr ⟨ho o,rfl⟩)

def allRows (R : System (Fin n) m) (rs : List (Fin m)) (roots : List (Fin n))
    (os : List (Copy R)) : List (Polynomial (Var R)) :=
  rs.map (sourceRow R) ++ (eqEdges R roots os).map equalityRow

theorem pull_literal (R : System (Fin n) m) (rs : List (Fin m)) (roots : List (Fin n))
    (os : List (Copy R)) (x : Fin n→Bool) (h : SourcePoint R x) :
    LiteralPoint (allRows R rs roots os) (pull x) := by
  refine ⟨?_,?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hp
      exact (pull_row R x r).trans (h.1 r)
    · obtain ⟨e,he,rfl⟩:=List.mem_map.mp hp
      rw [eval_equality_row]
      apply (same_anchor _ _).mpr
      exact congrArg x (eq_edge_origin R roots os e he)
  · obtain ⟨a,ha⟩:=h.2
    exact ⟨.inl a,ha⟩

theorem literal_coherence (R : System (Fin n) m) (rs : List (Fin m))
    (roots : List (Fin n)) (os : List (Copy R)) (hr : ∀ a,a∈roots) (ho : ∀ o,o∈os)
    (z : Var R→Bool) (hz : LiteralPoint (allRows R rs roots os) z) :
    z=pull (project z) := by
  apply coherence R roots os hr ho z
  intro e he
  rw [←eval_equality_row]
  exact hz.1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩))

theorem project_literal (R : System (Fin n) m) (rs : List (Fin m)) (roots : List (Fin n))
    (os : List (Copy R)) (hrs : ∀ r,r∈rs) (hr : ∀ a,a∈roots) (ho : ∀ o,o∈os)
    (z : Var R→Bool) (hz : LiteralPoint (allRows R rs roots os) z) :
    SourcePoint R (project z) := by
  have hc := literal_coherence R rs roots os hr ho z hz
  refine ⟨?_,?_⟩
  · intro r
    rw [←pull_row R (project z) r,←hc]
    exact hz.1 _ (List.mem_append_left _ (List.mem_map.mpr ⟨r,hrs r,rfl⟩))
  · obtain ⟨v,hv⟩:=hz.2
    exact ⟨origin v,by rw [hc] at hv; exact hv⟩

def canonicalRows (R : System (Fin n) m) : List (Polynomial (Var R)) :=
  allRows R (List.finRange m) (rootList n) (copies R)

def recoverSource {R : System (Fin n) m} (W : Var R→Var R→Bool) : Fin n→Bool :=
  project (diagonal W)

theorem canonical_unique (R : System (Fin n) m) (x : Fin n→Bool) :
    SourcePoint R x ↔ ∃! W : Var R→Var R→Bool,
      CoordinatePoint (canonicalRows R) W ∧ recoverSource W=x := by
  constructor
  · intro hx
    let z : Var R→Bool := pull x
    have hz := pull_literal R (List.finRange m) (rootList n) (copies R) x hx
    refine ⟨outer z,⟨outer_coordinate _ _ hz,?_⟩,?_⟩
    · rw [recoverSource,diagonal_outer]; rfl
    · intro W h
      obtain ⟨he,hpt⟩:=coordinate_factor _ W h.1
      have hc := literal_coherence R (List.finRange m) (rootList n) (copies R)
        (rootList_covers n) (copies_cover R) (diagonal W) hpt
      have hxproj : project (diagonal W)=x:=h.2
      calc
        W=outer (diagonal W):=he
        _=outer (pull (project (diagonal W))):=congrArg outer hc
        _=outer z:=by rw [hxproj]
  · rintro ⟨W,⟨hW,hr⟩,_⟩
    obtain ⟨he,hp⟩:=coordinate_factor _ W hW
    change project (diagonal W)=x at hr
    rw [←hr]
    exact project_literal R (List.finRange m) (rootList n) (copies R)
      List.mem_finRange (rootList_covers n) (copies_cover R) (diagonal W) hp

end ATG.PaperIVBalanced1078
