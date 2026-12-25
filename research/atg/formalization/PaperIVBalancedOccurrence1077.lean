import PaperIVBalanced1077

/-! Explicit literal polynomial rows and actual total occurrence bound
for the path-based copy compiler. Occurrence is measured by number of
equations containing a coordinate, not the total multiplicity of terms
(squares contribute one equation occurrence). -/
namespace ATG.PaperIVBalanced1077
open SparsePLSPoint

def touches {β : Type*} [DecidableEq β] (v : β) (e : β×β) : Bool :=
  decide (e.1=v ∨ e.2=v)

def edgeIncidence {β : Type*} [DecidableEq β] (v : β) (es : List (β×β)) : Nat :=
  es.countP (touches v)

theorem no_edge_incidence {β : Type*} [DecidableEq β] (v root : β) (l : List β)
    (h : v∉root::l) : edgeIncidence v (links root l)=0 := by
  apply List.countP_eq_zero.mpr
  intro e he ht
  obtain ⟨h1,h2⟩:=links_vertices root l e he
  change decide (e.1=v ∨ e.2=v)=true at ht
  rcases of_decide_eq_true ht with h'|h'
  · exact h (h' ▸ h1)
  · exact h (h' ▸ h2)

theorem root_incidence_le_one {β : Type*} [DecidableEq β] (root : β) (l : List β)
    (h : root∉l) : edgeIncidence root (links root l)≤1 := by
  cases l with
  | nil => simp [edgeIncidence,links]
  | cons a l =>
    change edgeIncidence root ((root,a)::links a l)≤1
    unfold edgeIncidence
    rw [List.countP_cons]
    have hz := no_edge_incidence root a l h
    change (links a l).countP (touches root)=0 at hz
    rw [hz]
    simp [touches]

theorem path_incidence_le_two {β : Type*} [DecidableEq β] (v root : β) (l : List β)
    (h : (root::l).Nodup) : edgeIncidence v (links root l)≤2 := by
  induction l generalizing root with
  | nil => simp [edgeIncidence,links]
  | cons a l ih =>
    have hr := (List.nodup_cons.mp h).1
    have htail := (List.nodup_cons.mp h).2
    by_cases he : v=root
    · subst v
      exact Nat.le_trans (root_incidence_le_one root (a::l) hr) (by decide)
    · change edgeIncidence v ((root,a)::links a l)≤2
      unfold edgeIncidence
      rw [List.countP_cons]
      by_cases ha : v=a
      · subst v
        have h' := root_incidence_le_one a l (List.nodup_cons.mp htail).1
        change (links a l).countP (touches a)≤1 at h'
        simp [touches]
        omega
      · have h' := ih a htail
        change (links a l).countP (touches v)≤2 at h'
        simp [touches,Ne.symm he,Ne.symm ha]
        exact h'

variable {α : Type*} [DecidableEq α] {m : Nat}

theorem root_not_fiber (zero : α) (R : System α m) (os : List (Occ m)) (a : α) :
    Sum.inl a∉fiber zero R os a := by simp [fiber]

theorem fiber_nodup (zero : α) (R : System α m) (os : List (Occ m)) (a : α)
    (h : os.Nodup) : (fiber zero R os a).Nodup:=by
  unfold fiber
  apply List.Nodup.map (fun _ _ h=> Sum.inr.inj h)
  exact List.Nodup.filter _ h

theorem fiber_path_degree (zero : α) (R : System α m) (os : List (Occ m)) (a : α)
    (h : os.Nodup) (v : Variable α m) :
    edgeIncidence v (links (.inl a) (fiber zero R os a))≤2 :=
  path_incidence_le_two v (.inl a) _ (List.nodup_cons.mpr
    ⟨root_not_fiber zero R os a,fiber_nodup zero R os a h⟩)

theorem only_own_fiber (zero : α) (R : System α m) (os : List (Occ m)) (a : α)
    (v : Variable α m) (h : v∈Sum.inl a::fiber zero R os a) :
    origin zero R v=a := by
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  · exact fiber_origin zero R os a v h

theorem foreign_path_degree_zero (zero : α) (R : System α m) (os : List (Occ m))
    (a : α) (v : Variable α m) (h : origin zero R v≠a) :
    edgeIncidence v (links (.inl a) (fiber zero R os a))=0 :=
  no_edge_incidence v (.inl a) _ (fun hv=>h (only_own_fiber zero R os a v hv))

theorem foreign_edges_degree_zero (zero : α) (R : System α m) (roots : List α)
    (os : List (Occ m)) (v : Variable α m) (h : origin zero R v∉roots) :
    edgeIncidence v (eqEdges zero R roots os)=0 := by
  induction roots with
  | nil => simp [edgeIncidence,eqEdges]
  | cons a l ih =>
    have ha : origin zero R v≠a:=fun he=>h (by simp [he])
    have hl : origin zero R v∉l:=fun h' =>h (List.mem_cons_of_mem _ h')
    have h1 := foreign_path_degree_zero zero R os a v ha
    have h2 := ih hl
    change edgeIncidence v ((links (.inl a) (fiber zero R os a))++eqEdges zero R l os)=0
    unfold edgeIncidence at *
    rw [List.countP_append,h1,h2]

theorem copy_degree_le_two (zero : α) (R : System α m) (roots : List α)
    (os : List (Occ m)) (hr : roots.Nodup) (ho : os.Nodup) (v : Variable α m) :
    edgeIncidence v (eqEdges zero R roots os)≤2 := by
  induction roots with
  | nil => simp [edgeIncidence,eqEdges]
  | cons a l ih =>
    have htail := (List.nodup_cons.mp hr).2
    change edgeIncidence v ((links (.inl a) (fiber zero R os a))++eqEdges zero R l os)≤2
    have hsplit : edgeIncidence v ((links (.inl a) (fiber zero R os a))++eqEdges zero R l os)=
        edgeIncidence v (links (.inl a) (fiber zero R os a))+edgeIncidence v (eqEdges zero R l os)
          := List.countP_append
    rw [hsplit]
    by_cases h : origin zero R v=a
    · rw [foreign_edges_degree_zero zero R l os v (by rw [h]; exact (List.nodup_cons.mp hr).1)]
      simpa using fiber_path_degree zero R os a ho v
    · rw [foreign_path_degree_zero zero R os a v h,zero_add]
      exact ih htail

abbrev Polynomial (β : Type*) := List (β×β)

def sourceRow (R : System α m) (r : Fin m) : Polynomial (Variable α m) :=
  (List.finRange 3).filterMap (liftedTerm R r)

def equalityRow {β : Type*} (e : β×β) : Polynomial β :=
  [(e.1,e.1),(e.2,e.2)]

def allRows (zero : α) (R : System α m) (rs : List (Fin m)) (roots : List α)
    (os : List (Occ m)) : List (Polynomial (Variable α m)) :=
  rs.map (sourceRow R) ++ (eqEdges zero R roots os).map equalityRow

def rowTouches {β : Type*} [DecidableEq β] (v : β) (p : Polynomial β) : Bool :=
  p.any (touches v)

def rowIncidence {β : Type*} [DecidableEq β] (v : β) (ps : List (Polynomial β)) : Nat :=
  ps.countP (rowTouches v)

theorem sourceRow_length_le_three (R : System α m) (r : Fin m) :
    (sourceRow R r).length≤3 := by
  unfold sourceRow
  simpa using (List.length_filterMap_le (liftedTerm R r) (List.finRange 3))

theorem source_pair_indices (R : System α m) (r : Fin m)
    (e : Variable α m×Variable α m) (h : e∈sourceRow R r) :
    ∃ j : Fin 3, e=(.inr (r,j,false),.inr (r,j,true)) := by
  obtain ⟨j,hj,h'⟩:=List.mem_filterMap.mp h
  cases he : R r j with
  | none => simp [liftedTerm,he] at h'
  | some q =>
    refine ⟨j,?_⟩
    simpa [liftedTerm,he] using h'.symm

theorem source_row_root_absent (R : System α m) (r : Fin m) (a : α) :
    rowTouches (.inl a) (sourceRow R r)=false := by
  cases hz : rowTouches (.inl a) (sourceRow R r) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨e,he,hv⟩:=List.any_eq_true.mp hz
    obtain ⟨j,rfl⟩:=source_pair_indices R r e he
    simp [touches] at hv

theorem source_row_copy_only (R : System α m) (r : Fin m) (o : Occ m)
    (h : rowTouches (.inr o) (sourceRow R r)=true) : r=o.1 := by
  obtain ⟨e,he,hv⟩:=List.any_eq_true.mp h
  obtain ⟨j,rfl⟩:=source_pair_indices R r e he
  have h' : Sum.inr (r,j,false)=Sum.inr o ∨ Sum.inr (r,j,true)=Sum.inr o :=
    of_decide_eq_true hv
  rcases h' with hl|hr
  · exact congrArg Prod.fst (Sum.inr.inj hl)
  · exact congrArg Prod.fst (Sum.inr.inj hr)

theorem source_degree_le_one (R : System α m) (rs : List (Fin m)) (hr : rs.Nodup)
    (v : Variable α m) : rowIncidence v (rs.map (sourceRow R))≤1 := by
  induction rs with
  | nil => simp [rowIncidence]
  | cons r l ih =>
    have htail := (List.nodup_cons.mp hr).2
    change ((sourceRow R r)::l.map (sourceRow R)).countP (rowTouches v)≤1
    rw [List.countP_cons]
    cases v with
    | inl a =>
      rw [source_row_root_absent R r a]
      simpa [rowIncidence] using ih htail
    | inr o =>
      cases ht : rowTouches (.inr o) (sourceRow R r)
      · simpa [ht,rowIncidence] using ih htail
      · have he:=source_row_copy_only R r o ht
        have hzero : (l.map (sourceRow R)).countP (rowTouches (.inr o))=0 := by
          apply List.countP_eq_zero.mpr
          intro p hp hpt
          obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hp
          have hj' := source_row_copy_only R j o hpt
          exact (List.nodup_cons.mp hr).1 ((he.trans hj'.symm) ▸ hj)
        simp [ht,hzero]

theorem equality_touch_exact (v : Variable α m) (e : Variable α m×Variable α m) :
    rowTouches v (equalityRow e)=touches v e := by
  simp [rowTouches,equalityRow,touches]

theorem whole_degree_le_three (zero : α) (R : System α m) (rs : List (Fin m))
    (roots : List α) (os : List (Occ m)) (hr : rs.Nodup) (hn : roots.Nodup)
    (ho : os.Nodup) (v : Variable α m) :
    rowIncidence v (allRows zero R rs roots os)≤3 := by
  have h1:=source_degree_le_one R rs hr v
  have h2:=copy_degree_le_two zero R roots os hn ho v
  unfold rowIncidence at *
  unfold allRows
  rw [List.countP_append,List.countP_map,List.countP_map]
  rw [List.countP_map] at h1
  have h' : (rowTouches v ∘ equalityRow)=touches v := by funext e; exact equality_touch_exact v e
  rw [h']
  unfold edgeIncidence at h2
  omega

theorem whole_rows_le_three (zero : α) (R : System α m) (rs : List (Fin m))
    (roots : List α) (os : List (Occ m)) (p : Polynomial (Variable α m))
    (h : p∈allRows zero R rs roots os) : p.length≤3 := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp h
    exact sourceRow_length_le_three R r
  · obtain ⟨e,he,rfl⟩:=List.mem_map.mp h
    simp [equalityRow]

#print axioms no_edge_incidence
#print axioms root_incidence_le_one
#print axioms path_incidence_le_two
#print axioms root_not_fiber
#print axioms fiber_nodup
#print axioms fiber_path_degree
#print axioms only_own_fiber
#print axioms foreign_path_degree_zero
#print axioms foreign_edges_degree_zero
#print axioms copy_degree_le_two
#print axioms sourceRow_length_le_three
#print axioms source_pair_indices
#print axioms source_row_root_absent
#print axioms source_row_copy_only
#print axioms source_degree_le_one
#print axioms equality_touch_exact
#print axioms whole_degree_le_three
#print axioms whole_rows_le_three
end ATG.PaperIVBalanced1077
