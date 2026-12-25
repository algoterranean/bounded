import PaperIPMMBadLower

/-! Exact extension criterion for finite layered edge constraints.
The only obstruction to completing them to true matching permutations
is a same-layer source or destination collision. This is the genuine
joint-consistency mechanism needed by a maximal-term query stage. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {N k : Nat}

def Conflict (e f : Edge N k) : Prop := e.layer=f.layer ∧ e≠f ∧ (e.src=f.src ∨ e.dst=f.dst)

def Consistent (U : Finset (Edge N k)) : Prop := ∀ e∈U,∀ f∈U,¬Conflict e f

theorem conflict_symm {e f : Edge N k} : Conflict e f↔Conflict f e := by
  unfold Conflict
  constructor <;> rintro ⟨hl,hn,hs|hd⟩ <;> exact ⟨hl.symm,Ne.symm hn,by first | exact Or.inl hs.symm | exact Or.inr hd.symm⟩

theorem present_no_conflict (G : Graph N k) (e f : Edge N k) (he:e∈edges G) (hf:f∈edges G) : ¬Conflict e f := by
  rw [mem_edges] at he hf
  rintro ⟨hl,hn,hs|hd⟩
  · unfold Present at he hf
    have hh : e.dst=f.dst := by rw [←he,←hf,hl,hs]
    exact hn (by cases e; cases f; simp_all)
  · unfold Present at he hf
    have hh : e.src=f.src := (G e.layer).injective (by rw [hl,hf,←hl,he,hd])
    exact hn (by cases e;cases f;simp_all)

theorem extended_consistent (G : Graph N k) (U : Finset (Edge N k)) (h:U⊆edges G) : Consistent U :=
  fun e he f hf=>present_no_conflict G e f (h he) (h hf)

def layerSet (U : Finset (Edge N k)) (j : Fin k) := U.filter fun e=>e.layer=j

def srcLayer (U : Finset (Edge N k)) (j : Fin k) (h:Consistent U) : (layerSet U j) ↪ Fin N where
  toFun e:=e.val.src
  inj' e f he:=by
    apply Subtype.ext
    have h1:=Finset.mem_filter.mp e.property
    have h2:=Finset.mem_filter.mp f.property
    by_contra hf
    exact (h _ h1.1 _ h2.1) ⟨h1.2.trans h2.2.symm,hf,Or.inl he⟩

def dstLayer (U : Finset (Edge N k)) (j : Fin k) (h:Consistent U) : (layerSet U j) ↪ Fin N where
  toFun e:=e.val.dst
  inj' e f he:=by
    apply Subtype.ext
    have h1:=Finset.mem_filter.mp e.property
    have h2:=Finset.mem_filter.mp f.property
    by_contra hf
    exact (h _ h1.1 _ h2.1) ⟨h1.2.trans h2.2.symm,hf,Or.inr he⟩

def extendLayer (U : Finset (Edge N k)) (j : Fin k) (h:Consistent U) : PartialPerm (srcLayer U j h) (dstLayer U j h) :=
  partialEquiv _ _ (Fintype.equivOfCardEq (by rw [outside_card,outside_card]))

def extendGraph (U : Finset (Edge N k)) (h:Consistent U) : Graph N k := fun j=>(extendLayer U j h).val

theorem extendGraph_edges (U : Finset (Edge N k)) (h:Consistent U) : U⊆edges (extendGraph U h) := by
  intro e he
  let a : layerSet U e.layer := ⟨e,Finset.mem_filter.mpr ⟨he,rfl⟩⟩
  exact (mem_edges _ _).mpr ((extendLayer U e.layer h).property a)

theorem consistent_iff_extension (U : Finset (Edge N k)) : Consistent U↔∃ G : Graph N k,U⊆edges G :=
  ⟨fun h=>⟨extendGraph U h,extendGraph_edges U h⟩,fun ⟨G,h⟩=>extended_consistent G U h⟩

/-- If two individually consistent finite edge sets fail to extend
jointly, a genuine source/destination collision crosses the two sets. -/
theorem cross_conflict (A B : Finset (Edge N k)) (hA:Consistent A) (hB:Consistent B) (h:¬Consistent (A∪B)) :
    ∃ e∈A,∃ f∈B,Conflict e f := by
  unfold Consistent at h
  push_neg at h
  obtain ⟨e,he,f,hf,hc⟩:=h
  rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hf with hf|hf
  · exact (hA e he f hf hc).elim
  · exact ⟨e,he,f,hf,hc⟩
  · exact ⟨f,hf,e,he,conflict_symm.mp hc⟩
  · exact (hB e he f hf hc).elim

/-- Conflict with a selected term that was already in the shared known
set cannot occur if the considered term was consistent with that set. -/
theorem conflict_unknown (E A B : Finset (Edge N k)) (hA:Consistent (E∪A)) (hB:Consistent (E∪B))
    (h:¬Consistent (E∪A∪B)) : ∃ e∈A,∃ f∈B,e∉E ∧ f∉E ∧ Conflict e f := by
  have hB' : Consistent B:=fun e he f hf=>hB e (Finset.mem_union_right _ he) f (Finset.mem_union_right _ hf)
  obtain ⟨e,he,f,hf,hc⟩:=cross_conflict (E∪A) B hA hB' h
  have he' : e∉E := fun hh=>hB e (Finset.mem_union_left _ hh) f (Finset.mem_union_right _ hf) hc
  have hf' : f∉E := fun hh=>hA e he f (Finset.mem_union_left _ hh) hc
  exact ⟨e,(Finset.mem_union.mp he).resolve_left he',f,hf,he',hf',hc⟩

#print axioms conflict_symm
#print axioms present_no_conflict
#print axioms extended_consistent
#print axioms extendGraph_edges
#print axioms consistent_iff_extension
#print axioms cross_conflict
#print axioms conflict_unknown
end
end PaperI.PMM
