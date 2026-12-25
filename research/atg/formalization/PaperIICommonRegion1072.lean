import PaperIIHardAnchor1072

/-! Countable compact-region refinement, the exact Baire step in
Rev941 common descent. The proof works directly with actual
ultrafilters on raw inputs, not an assumed topological Stone encoding.
A guard is allowed to denote a clopen P-type region. -/
namespace ATG.PaperII.CommonRegion1072
open Set Filter
variable {I : Type} (F : Filter I) (G : Set (Set I))
    (Good : Nat → Set (Set I)) (s : Set I)

def live (t : Set I) : Prop := NeBot (F ⊓ Filter.principal t)
def Region := {t : Set I // t ∈ G ∧ t ⊆ s ∧ live F t}
def absent (n : Nat) (t : Set I) : Prop :=
  ∀ U : Ultrafilter I, (U : Filter I) ≤ F → t ∈ (U : Filter I) →
    ∀ r∈Good n,r ∉ (U : Filter I)

theorem region_refinement
    (hs : s∈G) (hl : live F s)
    (hinter : ∀ a∈G,∀ b∈G,a∩b∈G)
    (hGood : ∀ n r,r∈Good n → r∈G)
    (noTotal : ∀ U : Ultrafilter I, (U : Filter I) ≤ F → s∈(U : Filter I) →
      ∃ n, ∀ r∈Good n,r ∉ (U : Filter I)) :
    ∃ t∈G,t⊆s ∧ live F t ∧ ∃ n,absent F Good n t := by
  classical
  by_contra hn
  have step : ∀ (a : Region F G s) (n : Nat),
      ∃ b : Region F G s, b.val⊆a.val ∧
        ∃ r∈Good n,b.val⊆r := by
    intro a n
    have hna : ¬ absent F Good n a.val := by
      intro hA
      exact hn ⟨a.val,a.property.1,a.property.2.1,a.property.2.2,n,hA⟩
    unfold absent at hna
    push_neg at hna
    obtain ⟨U,hF,hA,r,hr,hU⟩:=hna
    have ht : live F (a.val∩r) := by
      apply Filter.NeBot.mono (f := (U : Filter I)) (inferInstance : NeBot (U : Filter I))
      exact le_inf hF (Filter.le_principal_iff.mpr (Filter.inter_mem hA hU))
    exact ⟨⟨a.val∩r,hinter _ a.property.1 _ (hGood _ _ hr),
      fun _ hx => a.property.2.1 hx.1,ht⟩,Set.inter_subset_left,
      r,hr,Set.inter_subset_right⟩
  let next := fun (a : Region F G s) (n : Nat) => Classical.choose (step a n)
  let chain : Nat → Region F G s := Nat.rec ⟨s,hs,Set.Subset.rfl,hl⟩
    (fun n a => next a n)
  have descending : ∀ n, (chain (n+1)).val ⊆ (chain n).val :=
    fun n => (Classical.choose_spec (step (chain n) n)).1
  have anti : Antitone (fun n => (chain n).val) :=
    antitone_nat_of_succ_le descending
  let filters : Nat → Filter I := fun n => F ⊓ Filter.principal (chain n).val
  have af : Antitone filters := by
    intro a b hab
    exact inf_le_inf_left _ (Filter.principal_mono.mpr (anti hab))
  have hd : Directed (· ≥ ·) filters := by
    intro a b
    exact ⟨max a b,af (le_max_left _ _),af (le_max_right _ _)⟩
  have hbot : NeBot (⨅n,filters n) :=
    Filter.iInf_neBot_of_directed' hd (fun n => (chain n).property.2.2)
  obtain ⟨U,hU⟩:=Filter.exists_ultrafilter_iff.mpr hbot
  have hbelow : ∀ n,(U : Filter I) ≤ filters n := fun n=>hU.trans (iInf_le _ n)
  have hmem : ∀ n,(chain n).val ∈ (U : Filter I) :=
    fun n => Filter.le_principal_iff.mp ((hbelow n).trans inf_le_right)
  obtain ⟨n,hbad⟩ := noTotal U ((hbelow 0).trans inf_le_left)
    (Filter.mem_of_superset (hmem 0) (chain 0).property.2.1)
  obtain ⟨r,hr,hsub⟩ := (Classical.choose_spec (step (chain n) n)).2
  exact hbad r hr (Filter.mem_of_superset (hmem (n+1)) hsub)

theorem nested_regions (chain : Nat → Set I)
    (anti : Antitone chain) (hl : ∀ n, live F (chain n)) :
    ∃ U : Ultrafilter I, (U : Filter I) ≤ F ∧ ∀ n,chain n∈(U : Filter I) := by
  let filters : Nat → Filter I := fun n => F ⊓ Filter.principal (chain n)
  have af : Antitone filters := fun a b hab =>
    inf_le_inf_left _ (Filter.principal_mono.mpr (anti hab))
  have hd : Directed (· ≥ ·) filters := fun a b =>
    ⟨max a b,af (le_max_left _ _),af (le_max_right _ _)⟩
  obtain ⟨U,hU⟩:=Filter.exists_ultrafilter_iff.mpr
    (Filter.iInf_neBot_of_directed' hd hl)
  have hb : ∀ n,(U : Filter I) ≤ filters n := fun n=>hU.trans (iInf_le _ n)
  exact ⟨U,(hb 0).trans inf_le_left,
    fun n=>Filter.le_principal_iff.mp ((hb n).trans inf_le_right)⟩

#print axioms region_refinement
#print axioms nested_regions
end ATG.PaperII.CommonRegion1072
