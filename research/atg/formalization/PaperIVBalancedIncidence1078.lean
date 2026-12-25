import PaperIVBalancedPoint1078
namespace ATG.PaperIVBalanced1078
open PaperIVBalanced1077 SparsePLSPoint
variable {n m : Nat}
theorem root_not_fiber (R : System (Fin n) m) (os : List (Copy R)) (a : Fin n) :
    Sum.inl a∉fiber R os a := by simp [fiber]

theorem fiber_nodup (R : System (Fin n) m) (os : List (Copy R)) (a : Fin n)
    (h : os.Nodup) : (fiber R os a).Nodup:=by
  unfold fiber
  apply List.Nodup.map (fun _ _ h=> Sum.inr.inj h)
  exact List.Nodup.filter _ h

theorem fiber_path_degree (R : System (Fin n) m) (os : List (Copy R)) (a : Fin n)
    (h : os.Nodup) (v : Var R) :
    edgeIncidence v (links (.inl a) (fiber R os a))≤2 :=
  path_incidence_le_two v (.inl a) _ (List.nodup_cons.mpr
    ⟨root_not_fiber R os a,fiber_nodup R os a h⟩)

theorem only_own_fiber (R : System (Fin n) m) (os : List (Copy R)) (a : Fin n)
    (v : Var R) (h : v∈Sum.inl a::fiber R os a) :
    origin v=a := by
  rcases List.mem_cons.mp h with rfl|h
  · rfl
  · exact fiber_origin R os a v h

theorem foreign_path_degree_zero (R : System (Fin n) m) (os : List (Copy R))
    (a : Fin n) (v : Var R) (h : origin v≠a) :
    edgeIncidence v (links (.inl a) (fiber R os a))=0 :=
  no_edge_incidence v (.inl a) _ (fun hv=>h (only_own_fiber R os a v hv))

theorem foreign_edges_degree_zero (R : System (Fin n) m) (roots : List (Fin n))
    (os : List (Copy R)) (v : Var R) (h : origin v∉roots) :
    edgeIncidence v (eqEdges R roots os)=0 := by
  induction roots with
  | nil => simp [edgeIncidence,eqEdges]
  | cons a l ih =>
    have ha : origin v≠a:=fun he=>h (by simp [he])
    have hl : origin v∉l:=fun h' =>h (List.mem_cons_of_mem _ h')
    have h1 := foreign_path_degree_zero R os a v ha
    have h2 := ih hl
    change edgeIncidence v ((links (.inl a) (fiber R os a))++eqEdges R l os)=0
    unfold edgeIncidence at *
    rw [List.countP_append,h1,h2]

theorem copy_degree_le_two (R : System (Fin n) m) (roots : List (Fin n))
    (os : List (Copy R)) (hr : roots.Nodup) (ho : os.Nodup) (v : Var R) :
    edgeIncidence v (eqEdges R roots os)≤2 := by
  induction roots with
  | nil => simp [edgeIncidence,eqEdges]
  | cons a l ih =>
    have htail := (List.nodup_cons.mp hr).2
    change edgeIncidence v ((links (.inl a) (fiber R os a))++eqEdges R l os)≤2
    have hsplit : edgeIncidence v ((links (.inl a) (fiber R os a))++eqEdges R l os)=
        edgeIncidence v (links (.inl a) (fiber R os a))+edgeIncidence v (eqEdges R l os)
          := List.countP_append
    rw [hsplit]
    by_cases h : origin v=a
    · rw [foreign_edges_degree_zero R l os v (by rw [h]; exact (List.nodup_cons.mp hr).1)]
      simpa using fiber_path_degree R os a ho v
    · rw [foreign_path_degree_zero R os a v h,zero_add]
      exact ih htail

theorem sourceRow_length_le_three (R : System (Fin n) m) (r : Fin m) :
    (sourceRow R r).length≤3 := by
  unfold sourceRow
  simpa using (List.length_filterMap_le (lifted R r) (List.finRange 3))


theorem source_pair_indices (R : System (Fin n) m) (r : Fin m)
    (e : Var R×Var R) (h : e∈sourceRow R r) :
    ∃ a b : Copy R, e=(.inr a,.inr b) ∧ a.val.1=r ∧ b.val.1=r := by
  obtain ⟨j,hj,h'⟩:=List.mem_filterMap.mp h
  unfold lifted at h'
  split at h'
  · simp at h'
  · simp only [Option.some.injEq] at h'
    subst e
    exact ⟨_,_,rfl,rfl,rfl⟩

theorem source_row_root_absent (R : System (Fin n) m) (r : Fin m) (a : Fin n) :
    rowTouches (.inl a) (sourceRow R r)=false := by
  cases hz : rowTouches (.inl a) (sourceRow R r) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨e,he,hv⟩:=List.any_eq_true.mp hz
    obtain ⟨u,v,rfl,_,_⟩:=source_pair_indices R r e he
    simp [touches] at hv

theorem source_row_copy_only (R : System (Fin n) m) (r : Fin m) (o : Copy R)
    (h : rowTouches (.inr o) (sourceRow R r)=true) : r=o.val.1 := by
  obtain ⟨e,he,hv⟩:=List.any_eq_true.mp h
  obtain ⟨u,v,rfl,hu,hv'⟩:=source_pair_indices R r e he
  have h' : Sum.inr u=Sum.inr o ∨ Sum.inr v=Sum.inr o := of_decide_eq_true hv
  rcases h' with hl|hr
  · rw [Sum.inr.inj hl] at hu; exact hu.symm
  · rw [Sum.inr.inj hr] at hv'; exact hv'.symm

theorem source_degree_le_one (R : System (Fin n) m) (rs : List (Fin m)) (hr : rs.Nodup)
    (v : Var R) : rowIncidence v (rs.map (sourceRow R))≤1 := by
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

theorem equality_touch_exact (v : Var R) (e : Var R×Var R) :
    rowTouches v (equalityRow e)=touches v e := by
  simp [rowTouches,equalityRow,touches]

theorem whole_degree_le_three (R : System (Fin n) m) (rs : List (Fin m))
    (roots : List (Fin n)) (os : List (Copy R)) (hr : rs.Nodup) (hn : roots.Nodup)
    (ho : os.Nodup) (v : Var R) :
    rowIncidence v (allRows R rs roots os)≤3 := by
  have h1:=source_degree_le_one R rs hr v
  have h2:=copy_degree_le_two R roots os hn ho v
  unfold rowIncidence at *
  unfold allRows
  rw [List.countP_append,List.countP_map,List.countP_map]
  rw [List.countP_map] at h1
  have h' : (rowTouches v ∘ equalityRow)=touches v := by funext e; exact equality_touch_exact v e
  rw [h']
  unfold edgeIncidence at h2
  omega

theorem whole_rows_le_three (R : System (Fin n) m) (rs : List (Fin m))
    (roots : List (Fin n)) (os : List (Copy R)) (p : Polynomial (Var R))
    (h : p∈allRows R rs roots os) : p.length≤3 := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp h
    exact sourceRow_length_le_three R r
  · obtain ⟨e,he,rfl⟩:=List.mem_map.mp h
    simp [equalityRow]


end ATG.PaperIVBalanced1078
