import PaperIVBalancedIncidence1078
namespace ATG.PaperIVBalanced1078
open PaperIVBalanced1077 SparsePLSPoint
variable {n m : Nat}
theorem fiber_length_cons (R : System (Fin n) m) (os : List (Copy R))
    (o : Copy R) (a : Fin n) :
    (fiber R (o::os) a).length=(fiber R os a).length+
      (if o.val.2=a then 1 else 0) := by
  by_cases h : o.val.2=a <;> simp [fiber,h,Nat.add_comm]

theorem sum_fiber_length_cons (R : System (Fin n) m) (os : List (Copy R))
    (o : Copy R) (roots : List (Fin n)) :
    (roots.map (fun a=>(fiber R (o::os) a).length)).sum=
    (roots.map (fun a=>(fiber R os a).length)).sum+
      (roots.map (fun a=>if o.val.2=a then 1 else 0)).sum := by
  induction roots with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,fiber_length_cons]
    omega

theorem fiber_sum_length (R : System (Fin n) m) (roots : List (Fin n))
    (os : List (Copy R)) (hr : roots.Nodup)
    (hcover : ∀ o∈os, o.val.2∈roots) :
    (roots.map (fun a=>(fiber R os a).length)).sum=os.length := by
  induction os with
  | nil =>
    have h : ∀ a : Fin n, (fiber R [] a).length=0:=fun _=>rfl
    simp [h]
  | cons o l ih =>
    rw [sum_fiber_length_cons,ih (fun a ha=>hcover a (List.mem_cons_of_mem _ ha)),
      root_hit_one roots _ (hcover o (by simp)) hr]
    rfl

theorem eq_edges_exact_length (R : System (Fin n) m) (roots : List (Fin n))
    (os : List (Copy R)) (hr : roots.Nodup)
    (hcover : ∀ o∈os,o.val.2∈roots) :
    (eqEdges R roots os).length=os.length := by
  unfold eqEdges
  rw [List.length_flatMap]
  have he : (fun a : Fin n => (links (.inl a) (fiber R os a)).length) =
      fun a : Fin n => (fiber R os a).length := by funext a; exact links_length _ _
  change (roots.map (fun a : Fin n => (links (.inl a) (fiber R os a)).length)).sum=os.length
  rw [he]
  exact fiber_sum_length R roots os hr hcover

theorem all_rows_exact_length (R : System (Fin n) m) (rs : List (Fin m))
    (roots : List (Fin n)) (os : List (Copy R)) (hr : roots.Nodup)
    (hc : ∀ o∈os,o.val.2∈roots) :
    (allRows R rs roots os).length=rs.length+os.length := by
  simp [allRows,eq_edges_exact_length R roots os hr hc]


def rowSupport {β : Type*} [DecidableEq β] (p : Polynomial β) : Finset β :=
  (p.flatMap (fun e=>[e.1,e.2])).toFinset

theorem mem_rowSupport {β : Type*} [DecidableEq β] (p : Polynomial β) (v : β) :
    v∈rowSupport p ↔ ∃ e∈p,e.1=v ∨ e.2=v := by
  simp [rowSupport,List.mem_flatMap,eq_comm]

theorem source_support_copy (R : System (Fin n) m) (r : Fin m)
    (v : Var R) (h : v∈rowSupport (sourceRow R r)) :
    ∃ o : Copy R, v=.inr o ∧ o.val.1=r := by
  obtain ⟨e,he,hv⟩:=(mem_rowSupport _ _).mp h
  obtain ⟨a,b,rfl,ha,hb⟩:=source_pair_indices R r e he
  rcases hv with h|h
  · exact ⟨a,h.symm,ha⟩
  · exact ⟨b,h.symm,hb⟩

theorem source_support_le (R : System (Fin n) m) (r : Fin m) :
    (rowSupport (sourceRow R r)).card≤(supportList R r).length := by
  rw [←List.toFinset_card_of_nodup (support_nodup R r)]
  apply Finset.card_le_card_of_injOn origin
  · intro v hv
    obtain ⟨o,rfl,hr⟩:=source_support_copy R r v hv
    apply List.mem_toFinset.mpr
    apply (copy_mem_iff R r o.val.2).mp
    have h := o.property
    rw [←hr]
    exact h
  · intro v hv w hw h
    obtain ⟨a,rfl,ha⟩:=source_support_copy R r v hv
    obtain ⟨b,rfl,hb⟩:=source_support_copy R r w hw
    congr 1
    apply Subtype.ext
    exact Prod.ext (ha.trans hb.symm) h

theorem equality_support_le {β : Type*} [DecidableEq β] (e : β×β) :
    (rowSupport (equalityRow e)).card≤2 := by
  have h : rowSupport (equalityRow e) ⊆ ({e.1,e.2} : Finset β) := by
    intro v hv
    obtain ⟨q,hq,hv'⟩:=(mem_rowSupport _ _).mp hv
    simp [equalityRow] at hq
    rcases hq with rfl|rfl <;> simp_all
  exact Nat.le_trans (Finset.card_le_card h) (by
    by_cases he : e.1=e.2 <;> simp [he])

theorem all_support_le_three (R : System (Fin n) m) (rs : List (Fin m))
    (roots : List (Fin n)) (os : List (Copy R)) (hs : ∀ r,(supportList R r).length≤3)
    (p : Polynomial (Var R)) (hp : p∈allRows R rs roots os) :
    (rowSupport p).card≤3 := by
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hp
    exact (source_support_le R r).trans (hs r)
  · obtain ⟨e,he,rfl⟩:=List.mem_map.mp hp
    exact (equality_support_le e).trans (by decide)

def coordinateList (R : System (Fin n) m) : List (Var R) :=
  (rootList n).map Sum.inl ++ (copies R).map Sum.inr

theorem coordinateList_nodup (R : System (Fin n) m) : (coordinateList R).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨(rootList_nodup n).map (fun _ _ h=>Sum.inl.inj h),
    (copies_nodup R).map (fun _ _ h=>Sum.inr.inj h),?_⟩
  intro v hv hw
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hv
  obtain ⟨b,hb,h⟩:=List.mem_map.mp hw
  cases h

theorem coordinateList_covers (R : System (Fin n) m) (v : Var R) : v∈coordinateList R := by
  cases v with
  | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a,rootList_covers n a,rfl⟩)
  | inr o => exact List.mem_append_right _ (List.mem_map.mpr ⟨o,copies_cover R o,rfl⟩)

theorem coordinateList_size (R : System (Fin n) m) :
    (coordinateList R).length=n+(copies R).length := by
  simp [coordinateList,rootList]

theorem canonical_row_count (R : System (Fin n) m) :
    (canonicalRows R).length=m+(copies R).length := by
  rw [canonicalRows,all_rows_exact_length R _ _ _ (rootList_nodup n)
    (fun o _=>rootList_covers n o.val.2),List.length_finRange]

theorem copies_bound (R : System (Fin n) m) (hs : ∀ r,(supportList R r).length≤3) :
    (copies R).length≤3*m := by
  rw [copies_length]
  have hb (l : List (Fin m)) : (l.map (fun r=>(supportList R r).length)).sum≤3*l.length := by
    induction l with
    | nil => simp
    | cons r l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have h:=hs r
      omega
  simpa using hb (List.finRange m)

theorem canonical_sparsity (R : System (Fin n) m)
    (hs : ∀ r,(supportList R r).length≤3) :
    (∀ v,rowIncidence v (canonicalRows R)≤3) ∧
      (∀ p∈canonicalRows R,p.length≤3 ∧ (rowSupport p).card≤3) := by
  refine ⟨?_,?_⟩
  · intro v
    exact whole_degree_le_three R _ _ _ (List.nodup_finRange m)
      (rootList_nodup n) (copies_nodup R) v
  · intro p hp
    exact ⟨whole_rows_le_three R _ _ _ p hp,all_support_le_three R _ _ _ hs p hp⟩

end ATG.PaperIVBalanced1078
