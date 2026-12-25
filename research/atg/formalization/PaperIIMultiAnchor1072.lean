import PaperIIExtension
import PaperIIConeNative

/-! Rev941 thm:multianchor. One actual witness extension preserving
an arbitrary family of old negative keys. Its obstruction is a fixed
nonempty finite disjunction, not an individual reduction. The guard
and transformer families have explicit finite native closure hypotheses. -/
namespace ATG.PaperII.MultiAnchor1072
open Set Filter ConeNative
abbrev V := RawParser.verify
abbrev Trans (I : Type) := I → Word → Word
variable {I J : Type} (U : Ultrafilter I) (G : Set (Set I))
    (T : Set (Trans I)) (f : I → Word) (B : J → I → Word)

def good (s : Set I) : Prop := Extension.goodGuard U G s

def Tests (l : List (J × Trans I)) : Prop := ∀ e ∈ l, e.2 ∈ T

def slice (s : Set I) (l : List (J × Trans I)) : Set (I × Word) :=
  {p | p.1 ∈ s ∧ V (f p.1) p.2 = true ∧
    ∀ e ∈ l, V (B e.1 p.1) (e.2 p.1 p.2) = false}

def consistent : Prop := ∀ s, good U G s → ∀ l, Tests T l →
  (slice f B s l).Nonempty

def extension (W : Ultrafilter (I × Word)) : Prop :=
  Extension.preservesOld U G W ∧
  {p : I × Word | V (f p.1) p.2 = true} ∈ (W : Filter _) ∧
  ∀ j t, t ∈ T → {p : I × Word | V (B j p.1) (t p.1 p.2) = false} ∈ (W : Filter _)

def basis (hg0 : (Set.univ : Set I) ∈ G)
    (hgI : ∀ s ∈ G, ∀ t ∈ G, s ∩ t ∈ G) : FilterBasis (I × Word) where
  sets := {z | ∃ s l, good U G s ∧ Tests T l ∧ z = slice f B s l}
  nonempty := ⟨slice f B Set.univ [],Set.univ,[],⟨hg0,Filter.univ_mem⟩,by simp [Tests],rfl⟩
  inter_sets := by
    rintro z z' ⟨s,l,hs,hl,rfl⟩ ⟨s',l',hs',hl',rfl⟩
    refine ⟨slice f B (s∩s') (l++l'),?_,?_⟩
    · exact ⟨s∩s',l++l',⟨hgI s hs.1 s' hs'.1,Filter.inter_mem hs.2 hs'.2⟩,
        fun e he => (List.mem_append.mp he).elim (hl e) (hl' e),rfl⟩
    · intro p hp
      exact ⟨⟨hp.1.1,hp.2.1,fun e he => hp.2.2 e (List.mem_append_left _ he)⟩,
        ⟨hp.1.2,hp.2.1,fun e he => hp.2.2 e (List.mem_append_right _ he)⟩⟩

theorem basis_neBot (hg0 : (Set.univ : Set I) ∈ G)
    (hgI : ∀ s ∈ G, ∀ t ∈ G, s ∩ t ∈ G)
    (hc : consistent U G T f B) :
    Filter.NeBot (basis U G T f B hg0 hgI).filter := by
  constructor
  intro h
  have he : (∅ : Set (I × Word)) ∈ (basis U G T f B hg0 hgI).filter := by
    rw [h]; exact Filter.mem_bot
  obtain ⟨z,⟨s,l,hs,hl,rfl⟩,hz⟩ := ((basis U G T f B hg0 hgI).mem_filter_iff).mp he
  obtain ⟨p,hp⟩ := hc s hs l hl
  exact hz hp

theorem extend (hg0 : (Set.univ : Set I) ∈ G)
    (hgI : ∀ s ∈ G, ∀ t ∈ G, s ∩ t ∈ G)
    (hc : consistent U G T f B) :
    ∃ W : Ultrafilter (I × Word), extension U G T f B W := by
  let A := basis U G T f B hg0 hgI
  obtain ⟨W,hW⟩ := Filter.exists_ultrafilter_iff.mpr (basis_neBot U G T f B hg0 hgI hc)
  refine ⟨W,?_,?_,?_⟩
  · intro s hs
    apply hW
    exact Filter.mem_of_superset (A.mem_filter_of_mem (show slice f B s [] ∈ A from
      ⟨s,[],hs,by simp [Tests],rfl⟩)) (fun _ hp => hp.1)
  · apply hW
    exact Filter.mem_of_superset (A.mem_filter_of_mem (show slice f B Set.univ [] ∈ A from
      ⟨Set.univ,[],⟨hg0,Filter.univ_mem⟩,by simp [Tests],rfl⟩)) (fun _ hp => hp.2.1)
  · intro j t ht
    apply hW
    exact Filter.mem_of_superset (A.mem_filter_of_mem (show slice f B Set.univ [(j,t)] ∈ A from
      ⟨Set.univ,[(j,t)],⟨hg0,Filter.univ_mem⟩,by simpa [Tests] using ht,rfl⟩))
      (fun _ hp => hp.2.2 (j,t) (by simp))

theorem all_failed (W : Ultrafilter (I × Word))
    (h : extension U G T f B W) (l : List (J × Trans I)) (hl : Tests T l) :
    {p : I × Word | ∀ e∈l,V (B e.1 p.1) (e.2 p.1 p.2) = false} ∈ (W : Filter _) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have h0 := h.2.2 e.1 e.2 (hl e (by simp))
    have h1 := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
    apply Filter.mem_of_superset (Filter.inter_mem h0 h1)
    intro p hp a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hp.1
    · exact hp.2 a ha

theorem extension_consistent (W : Ultrafilter (I × Word))
    (h : extension U G T f B W) : consistent U G T f B := by
  intro s hs l hl
  exact Filter.nonempty_of_mem (Filter.mem_of_superset
    (Filter.inter_mem (h.1 s hs) (Filter.inter_mem h.2.1 (all_failed U G T f B W h l hl)))
    (show _ ⊆ slice f B s l from fun _ h => h))

theorem extension_iff_consistency (hg0 : (Set.univ : Set I) ∈ G)
    (hgI : ∀ s ∈ G, ∀ t ∈ G, s ∩ t ∈ G) :
    (∃ W : Ultrafilter (I × Word), extension U G T f B W) ↔ consistent U G T f B :=
  ⟨fun ⟨W,hW⟩ => extension_consistent U G T f B W hW,extend U G T f B hg0 hgI⟩

#print axioms basis_neBot
#print axioms extend
#print axioms all_failed
#print axioms extension_consistent
#print axioms extension_iff_consistency
end ATG.PaperII.MultiAnchor1072
