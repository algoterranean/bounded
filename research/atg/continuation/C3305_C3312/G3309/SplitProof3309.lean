import Std
namespace G3309

def allowed {I B : Type} (label : I→B) (present : B→Prop) (a : I→Prop) : Prop :=
  ∀i,a i→present (label i)

def clause {I : Type} (negative positive : List I) (a : I→Prop) : Prop :=
  (∃i,i∈negative∧¬a i)∨(∃i,i∈positive∧a i)

-- Actual guard-only lemma applies to every allowed coefficient mask,
-- not merely to those satisfying a context's affine equations.
theorem cut_conflict {I B : Type} (label : I→B) (present : B→Prop)
    (negative positive : List I) (a:I→Prop)
    (sound : ∀b:I→Prop,allowed label present b→clause negative positive b)
    (violated : ¬clause negative positive a) :
    ∃i,i∈negative∧¬present (label i) := by
  classical
  apply Classical.byContradiction; intro h
  have hall : allowed label present (fun i=>i∈negative) := by
    intro i hi
    apply Classical.byContradiction; intro hn
    exact h ⟨i,hi,hn⟩
  rcases sound _ hall with ⟨i,hi,hnot⟩|⟨i,hi,hneg⟩
  · exact hnot hi
  · have ha : a i := by
      apply Classical.byContradiction; intro hnot
      exact violated (Or.inl ⟨i,hneg,hnot⟩)
    exact violated (Or.inr ⟨i,hi,ha⟩)

theorem violated_negative_active {I : Type} (negative positive : List I) (a:I→Prop)
    (violated : ¬clause negative positive a):
    ∀i,i∈negative→a i := by
  classical
  intro i hi
  apply Classical.byContradiction; intro h
  exact violated (Or.inl ⟨i,hi,h⟩)

theorem violated_positive_inactive {I : Type} (negative positive : List I) (a:I→Prop)
    (violated : ¬clause negative positive a):
    ∀i,i∈positive→¬a i :=
  fun i hi ha=>violated (Or.inr ⟨i,hi,ha⟩)

structure GuardCut (I : Type) where
  negative : List I
  positive : List I

-- Given a literal full-span solution and an actual checked refutation
-- of affine body plus guard-only projected cuts, find one violated cut.
-- The source proof checker semantics is supplied by the actual theorem
-- about each concrete proof, not inferred from syntactic size.
theorem extract_split_cut {I B : Type} (label : I→B) (present : B→Prop)
    (cuts : List (GuardCut I)) (a:I→Prop) (affine : (I→Prop)→Prop)
    (ha:affine a)
    (sound : ∀c∈cuts,∀b:I→Prop,allowed label present b→clause c.negative c.positive b)
    (final : ∀b,affine b→(∀c∈cuts,clause c.negative c.positive b)→False):
    ∃c∈cuts,(∀i,i∈c.negative→a i)∧∃i,i∈c.negative∧¬present (label i):=by
  classical
  have hv:∃c∈cuts,¬clause c.negative c.positive a:=by
    apply Classical.byContradiction; intro h
    apply final a ha
    intro c hc
    apply Classical.byContradiction; intro hf
    exact h ⟨c,hc,hf⟩
  obtain ⟨c,hc,hv⟩:=hv
  exact ⟨c,hc,violated_negative_active _ _ _ hv,cut_conflict label present _ _ _ (sound c hc) hv⟩

-- Cardinality of duplicate-free negative coefficient support, proved
-- directly by erasing one member from the known sparse affine solution.
theorem nodup_subset_length {I : Type} [DecidableEq I]
    (xs ys:List I)(hn:xs.Nodup)(hs:∀i∈xs,i∈ys):xs.length≤ys.length:=by
  induction xs generalizing ys with
  | nil=>simp
  | cons x xs ih=>
    have hx:x∈ys:=hs x (by simp)
    obtain ⟨hne,hnd⟩:=List.nodup_cons.mp hn
    have hsub:∀i∈xs,i∈ys.erase x:=by
      intro i hi
      have hix:i≠x:=fun h=>hne (h ▸ hi)
      exact (List.mem_erase_of_ne hix).mpr (hs i (List.mem_cons_of_mem _ hi))
    have hb:=ih (ys.erase x) hnd hsub
    rw [List.length_erase_of_mem hx] at hb
    have hspos:0<ys.length:=by
      cases ys with
      | nil=>simp at hx
      | cons y ys=>simp
    simp only [List.length_cons]
    omega

-- Sparse affine solution means every violated, duplicate-free cut has
-- at most the solution's weight in negative columns. This requires no
-- rank-loss bound and no global bound on projected cut widths.
theorem sparse_split_cut {I B:Type} [DecidableEq I]
    (label:I→B)(present:B→Prop)(cuts:List (GuardCut I))(support:List I)
    (affine:(I→Prop)→Prop)
    (ha:affine (fun i=>i∈support))
    (nodup:∀c∈cuts,c.negative.Nodup)
    (sound:∀c∈cuts,∀b:I→Prop,allowed label present b→clause c.negative c.positive b)
    (final:∀b,affine b→(∀c∈cuts,clause c.negative c.positive b)→False):
    ∃c∈cuts,c.negative.length≤support.length∧∃i,i∈c.negative∧¬present (label i):=by
  obtain ⟨c,hc,hs,hm⟩:=extract_split_cut label present cuts (fun i=>i∈support) affine ha sound final
  exact ⟨c,hc,nodup_subset_length c.negative support (nodup c hc) hs,hm⟩

-- No status query: extension of an explicit maximal positive list by an
-- unrepresented candidate would violate an already-hardwired max count.
theorem maximum_label_absent {B:Type} (present:B→Prop) (pool chosen:List B)
    (hsubset:∀x∈chosen,x∈pool) (hn:chosen.Nodup)
    (hp:∀x∈chosen,present x) (k:Nat)(hlen:chosen.length=k)
    (max:∀L:List B,L.Nodup→(∀x∈L,x∈pool)→(∀x∈L,present x)→L.length≤k)
    (x:B)(hx:x∈pool)(hnew:x∉chosen):¬present x:=by
  intro h
  have hh:=max (x::chosen) (List.nodup_cons.mpr ⟨hnew,hn⟩)
    (fun y hy=>by rcases List.mem_cons.mp hy with rfl|hm; exact hx;exact hsubset y hm)
    (fun y hy=>by rcases List.mem_cons.mp hy with rfl|hm;exact h;exact hp y hm)
  simp only [List.length_cons,hlen] at hh
  omega

-- Finite hardwired recurring-choice argument: if a bounded pool has
-- at least one absent label, any maximum positive list omits a label.
theorem pool_missing {B:Type} (present:B→Prop) (pool chosen:List B)
    (missing:∃x,x∈pool∧¬present x)
    (hp:∀x∈chosen,present x):∃x,x∈pool∧x∉chosen:=by
  obtain ⟨x,hx,hn⟩:=missing
  exact ⟨x,hx,fun hm=>hn (hp x hm)⟩

-- A context-dependent consequence need not imply absence:
-- true label, affine equation forces its coefficient to zero.
theorem contextual_counterexample:
    let label := fun _ : Unit=>()
    let present := fun _ : Unit=>True
    let affine := fun b:Unit→Prop=>¬b ()
    (∀b:Unit→Prop,allowed label present b→affine b→clause [()] [] b) ∧
    present () ∧ ¬(∀b:Unit→Prop,allowed label present b→clause [()] [] b):=by
  refine ⟨?_,trivial,?_⟩
  · intro b _ h
    exact Or.inl ⟨(),by simp,h⟩
  · intro h
    have hh:=h (fun _=>True) (fun _ _=>trivial)
    rcases hh with ⟨i,_,h⟩|⟨i,h,_⟩
    · exact h trivial
    · exact List.not_mem_nil h

#print axioms cut_conflict
#print axioms violated_negative_active
#print axioms violated_positive_inactive
#print axioms extract_split_cut
#print axioms nodup_subset_length
#print axioms sparse_split_cut
#print axioms maximum_label_absent
#print axioms pool_missing
#print axioms contextual_counterexample
end G3309
