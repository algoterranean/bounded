import PaperII
import Mathlib.ModelTheory.Satisfiability

/-! Actual ultrafilter realization of the finite witness-extension criterion.
The verifier is the executable marked raw CNF verifier from PaperII.
The allowed old guards and substitutions are explicit families; their
identification with the ordinary FP routines is a separate resource theorem. -/
namespace ATG.PaperII.Extension
open Set Filter

abbrev V := RawParser.verify

variable {I : Type}
variable (U : Ultrafilter I)
variable (G : Set (Set I))
variable (T : Set (I → Word → Word))
variable (f a : I → Word)

def goodGuard (s : Set I) : Prop := s ∈ G ∧ s ∈ (U : Filter I)

def slice (s : Set I) (ts : List (I → Word → Word)) : Set (I × Word) :=
  {p | p.1 ∈ s ∧ V (f p.1) p.2 = true ∧
    ∀ t ∈ ts, V (a p.1) (t p.1 p.2) = false}

def finiteConsistency : Prop :=
  ∀ s, goodGuard U G s → ∀ ts : List (I → Word → Word),
    (∀ t ∈ ts, t ∈ T) → (slice f a s ts).Nonempty

def preservesOld (W : Ultrafilter (I × Word)) : Prop :=
  ∀ s, goodGuard U G s → Prod.fst ⁻¹' s ∈ (W : Filter (I × Word))

def realizesExtension (W : Ultrafilter (I × Word)) : Prop :=
  preservesOld U G W ∧
  {p : I × Word | V (f p.1) p.2 = true} ∈ (W : Filter (I × Word)) ∧
  ∀ t ∈ T, {p : I × Word | V (a p.1) (t p.1 p.2) = false} ∈
    (W : Filter (I × Word))

/-- Genuine filter basis: the source checking assignment and all finite
failed transformations stay in each basis set. -/
def extBasis (hg0 : (Set.univ : Set I) ∈ G)
    (hgI : ∀ s ∈ G, ∀ t ∈ G, s ∩ t ∈ G) : FilterBasis (I × Word) where
  sets := {z | ∃ s ts, goodGuard U G s ∧
    (∀ t ∈ ts, t ∈ T) ∧ z = slice f a s ts}
  nonempty := ⟨slice f a Set.univ [], Set.univ,[],⟨hg0,Filter.univ_mem⟩,
    by simp,rfl⟩
  inter_sets := by
    intro z z' hz hz'
    rcases hz with ⟨s,ts,hs,hts,rfl⟩
    rcases hz' with ⟨s',ts',hs',hts',rfl⟩
    refine ⟨slice f a (s∩s') (ts++ts'),?_,?_⟩
    · exact ⟨s∩s',ts++ts',⟨hgI s hs.1 s' hs'.1,Filter.inter_mem hs.2 hs'.2⟩,
        fun t ht => (List.mem_append.mp ht).elim (hts t) (hts' t),rfl⟩
    · intro p hp
      exact ⟨⟨hp.1.1,hp.2.1,fun t ht => hp.2.2 t (List.mem_append_left _ ht)⟩,
        ⟨hp.1.2,hp.2.1,fun t ht => hp.2.2 t (List.mem_append_right _ ht)⟩⟩

theorem extBasis_neBot
    (hg0 : (Set.univ : Set I) ∈ G)
    (hgI : ∀ s ∈ G, ∀ t ∈ G, s ∩ t ∈ G)
    (hc : finiteConsistency U G T f a) :
    Filter.NeBot (extBasis U G T f a hg0 hgI).filter := by
  constructor
  intro h
  have hempty : (∅ : Set (I × Word)) ∈ (extBasis U G T f a hg0 hgI).filter := by
    rw [h]
    exact Filter.mem_bot
  rcases ((extBasis U G T f a hg0 hgI).mem_filter_iff).mp hempty with
    ⟨z,⟨s,ts,hs,hts,rfl⟩,hz⟩
  rcases hc s hs ts hts with ⟨p,hp⟩
  exact hz hp

theorem basis_extension
    (hg0 : (Set.univ : Set I) ∈ G)
    (hgI : ∀ s ∈ G, ∀ t ∈ G, s ∩ t ∈ G)
    (hc : finiteConsistency U G T f a) :
    ∃ W : Ultrafilter (I × Word), realizesExtension U G T f a W := by
  let B := extBasis U G T f a hg0 hgI
  have hb : Filter.NeBot B.filter := extBasis_neBot U G T f a hg0 hgI hc
  rcases Filter.exists_ultrafilter_iff.mpr hb with ⟨W,hW⟩
  refine ⟨W,?_,?_,?_⟩
  · intro s hs
    apply hW
    apply Filter.mem_of_superset (B.mem_filter_of_mem (show slice f a s [] ∈ B from
      ⟨s,[],hs,by simp,rfl⟩))
    intro p hp
    exact hp.1
  · apply hW
    apply Filter.mem_of_superset (B.mem_filter_of_mem
      (show slice f a Set.univ [] ∈ B from
        ⟨Set.univ,[],⟨hg0,Filter.univ_mem⟩,by simp,rfl⟩))
    intro p hp
    exact hp.2.1
  · intro t ht
    apply hW
    apply Filter.mem_of_superset (B.mem_filter_of_mem
      (show slice f a Set.univ [t] ∈ B from
        ⟨Set.univ,[t],⟨hg0,Filter.univ_mem⟩,by simpa using ht,rfl⟩))
    intro p hp
    exact hp.2.2 t (by simp)

theorem all_failed (W : Ultrafilter (I × Word))
    (h : realizesExtension U G T f a W) (ts : List (I → Word → Word))
    (ht : ∀ t ∈ ts,t ∈ T) :
    {p : I × Word | ∀ t ∈ ts,V (a p.1) (t p.1 p.2) = false} ∈
      (W : Filter (I × Word)) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
      have ht0 := h.2.2 t (ht t (by simp))
      have hts := ih (fun t ht' => ht t (List.mem_cons_of_mem _ ht'))
      apply Filter.mem_of_superset (Filter.inter_mem ht0 hts)
      intro p hp r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp.1
      · exact hp.2 r hr

theorem extension_consistency (W : Ultrafilter (I × Word))
    (h : realizesExtension U G T f a W) :
    finiteConsistency U G T f a := by
  intro s hs ts ht
  have hp := h.1 s hs
  have hf := h.2.1
  have hd := all_failed U G T f a W h ts ht
  have hm : slice f a s ts ∈ (W : Filter (I × Word)) :=
    Filter.mem_of_superset (Filter.inter_mem hp (Filter.inter_mem hf hd))
      (fun _ h => h)
  exact Filter.nonempty_of_mem hm

theorem extension_iff
    (hg0 : (Set.univ : Set I) ∈ G)
    (hgI : ∀ s ∈ G, ∀ t ∈ G, s ∩ t ∈ G) :
    (∃ W : Ultrafilter (I × Word), realizesExtension U G T f a W) ↔
      finiteConsistency U G T f a :=
  ⟨fun ⟨W,hW⟩ => extension_consistency U G T f a W hW,
    basis_extension U G T f a hg0 hgI⟩

/-- The precise global preserving implication on an old large guard. -/
def reduction : Prop :=
  ∃ s, goodGuard U G s ∧ ∃ t ∈ T, ∀ x w, x ∈ s → V (f x) w = true →
    V (a x) (t x w) = true

def portfolioClosed : Prop :=
  ∀ ts : List (I → Word → Word), (∀ t ∈ ts,t ∈ T) →
    portfolio V a [] ts ∈ T

theorem reduction_obstructs_consistency
    (h : reduction U G T f a) : ¬ finiteConsistency U G T f a := by
  rintro hc
  rcases h with ⟨s,hs,t,ht,hok⟩
  rcases hc s hs [t] (by simpa using ht) with ⟨p,hp⟩
  have hh := hok p.1 p.2 hp.1 hp.2.1
  rw [hp.2.2 t (by simp)] at hh
  contradiction

theorem obstruction_gives_reduction
    (hc : portfolioClosed T a) (hn : ¬ finiteConsistency U G T f a) :
    reduction U G T f a := by
  classical
  unfold finiteConsistency at hn
  push_neg at hn
  rcases hn with ⟨s,hs,ts,ht,hbad⟩
  refine ⟨s,hs,portfolio V a [] ts,hc ts ht,?_⟩
  intro x w hx hw
  have hh : ∃ t ∈ ts,V (a x) (t x w) = true := by
    by_contra hn
    have hh : (x,w) ∈ slice f a s ts := by
      refine ⟨hx,hw,?_⟩
      intro t ht'
      cases hb : V (a x) (t x w)
      · rfl
      · exact False.elim (hn ⟨t,ht',hb⟩)
    rw [hbad] at hh
    exact hh
  unfold portfolio
  apply firstValid_verifies
  rcases hh with ⟨t,htt,hv⟩
  exact ⟨t x w,List.mem_map.mpr ⟨t,htt,rfl⟩,hv⟩

theorem native_extension_iff_no_reduction
    (hg0 : (Set.univ : Set I) ∈ G)
    (hgI : ∀ s ∈ G, ∀ t ∈ G, s ∩ t ∈ G)
    (hc : portfolioClosed T a) :
    (∃ W : Ultrafilter (I × Word), realizesExtension U G T f a W) ↔
      ¬ reduction U G T f a := by
  rw [extension_iff U G T f a hg0 hgI]
  exact ⟨fun he hr => reduction_obstructs_consistency U G T f a hr he,
    fun hn => Classical.byContradiction
      (fun h => hn (obstruction_gives_reduction U G T f a hc h))⟩

#print axioms extBasis_neBot
#print axioms basis_extension
#print axioms all_failed
#print axioms extension_consistency
#print axioms extension_iff
#print axioms reduction_obstructs_consistency
#print axioms obstruction_gives_reduction
#print axioms native_extension_iff_no_reduction
end ATG.PaperII.Extension

namespace ATG.PaperII.Extension
open Set Filter
variable {I : Type} (U : Ultrafilter I) (T : Set (I → Word → Word))
  (f a : I → Word)

/-- The full-U case is genuinely stronger: even noncomputable old events
are transported. -/
theorem full_projection (W : Ultrafilter (I × Word))
    (h : realizesExtension U Set.univ T f a W) :
    W.map Prod.fst = U := by
  apply Ultrafilter.eq_of_le
  intro s hs
  exact h.1 s ⟨Set.mem_univ _,hs⟩

def witnessFiber (ts : List (I → Word → Word)) : Set I :=
  {x | ∃ w, V (f x) w = true ∧ ∀ t ∈ ts,V (a x) (t x w) = false}

theorem full_consistency_iff_fibers :
    finiteConsistency U Set.univ T f a ↔
      ∀ ts : List (I → Word → Word),(∀ t ∈ ts,t ∈ T) →
        witnessFiber f a ts ∈ (U : Filter I) := by
  constructor
  · intro hc ts ht
    by_contra hn
    have hc' : (witnessFiber f a ts)ᶜ ∈ (U : Filter I) :=
      (Ultrafilter.compl_mem_iff_notMem).mpr hn
    rcases hc _ ⟨Set.mem_univ _,hc'⟩ ts ht with ⟨p,hp⟩
    exact hp.1 ⟨p.2,hp.2⟩
  · intro hc s hs ts ht
    have hm := Filter.inter_mem hs.2 (hc ts ht)
    rcases Filter.nonempty_of_mem hm with ⟨x,hx⟩
    rcases hx.2 with ⟨w,hw⟩
    exact ⟨(x,w),hx.1,hw⟩

/-- Real full-U extension iff every finite actual failure fiber is U-large. -/
theorem full_extension_iff_fibers :
    (∃ W : Ultrafilter (I × Word), W.map Prod.fst = U ∧
      {p : I × Word | V (f p.1) p.2 = true} ∈ (W : Filter (I × Word)) ∧
      ∀ t ∈ T,{p : I × Word | V (a p.1) (t p.1 p.2) = false} ∈
        (W : Filter (I × Word))) ↔
      ∀ ts : List (I → Word → Word),(∀ t ∈ ts,t ∈ T) →
        witnessFiber f a ts ∈ (U : Filter I) := by
  rw [←full_consistency_iff_fibers U T f a,
    ←extension_iff U Set.univ T f a (Set.mem_univ _) (fun _ _ _ _ => Set.mem_univ _)]
  constructor
  · rintro ⟨W,hm,hf,ht⟩
    refine ⟨W,?_,hf,ht⟩
    intro s hs
    change s ∈ ((W.map Prod.fst : Ultrafilter I) : Filter I)
    rw [hm]
    exact hs.2
  · rintro ⟨W,hW⟩
    exact ⟨W,full_projection U T f a W hW,hW.2⟩

#print axioms full_projection
#print axioms full_consistency_iff_fibers
#print axioms full_extension_iff_fibers
end ATG.PaperII.Extension

namespace ATG.PaperII.Extension
open Set Filter
variable {I : Type} (U : Ultrafilter I) (G : Set (Set I))
  (T : Set (I → Word → Word)) (f a : I → Word)

/-- A localized ambient-negative guard-cover condition, only for the actual
finite witness fibers used by this extension, not for all NP languages. -/
def negativeFiberGuardCover : Prop :=
  ∀ ts : List (I → Word → Word), (∀ t ∈ ts,t ∈ T) →
    witnessFiber f a ts ∉ (U : Filter I) →
      ∃ s, goodGuard U G s ∧ s ⊆ (witnessFiber f a ts)ᶜ

theorem local_guard_cover_transfer
    (hcover : negativeFiberGuardCover U G T f a)
    (h : finiteConsistency U G T f a) :
    finiteConsistency U Set.univ T f a := by
  apply (full_consistency_iff_fibers U T f a).mpr
  intro ts ht
  by_contra hn
  rcases hcover ts ht hn with ⟨s,hs,hsub⟩
  rcases h s hs ts ht with ⟨p,hp⟩
  exact (hsub hp.1) ⟨p.2,hp.2⟩

theorem local_guard_no_reduction_full_extension
    (hg0 : (Set.univ : Set I) ∈ G)
    (hgI : ∀ s ∈ G, ∀ t ∈ G, s ∩ t ∈ G)
    (hc : portfolioClosed T a)
    (hcover : negativeFiberGuardCover U G T f a)
    (hn : ¬ reduction U G T f a) :
    ∃ W : Ultrafilter (I × Word), W.map Prod.fst = U ∧
      {p : I × Word | V (f p.1) p.2 = true} ∈ (W : Filter (I × Word)) ∧
      ∀ t ∈ T,{p : I × Word | V (a p.1) (t p.1 p.2) = false} ∈
        (W : Filter (I × Word)) := by
  have h := (native_extension_iff_no_reduction U G T f a hg0 hgI hc).mpr hn
  have hc' := (extension_iff U G T f a hg0 hgI).mp h
  exact (full_extension_iff_fibers U T f a).mpr
    ((full_consistency_iff_fibers U T f a).mp
      (local_guard_cover_transfer U G T f a hcover hc'))

#print axioms local_guard_cover_transfer
#print axioms local_guard_no_reduction_full_extension
end ATG.PaperII.Extension
