import PaperIPMMFreeEncoding
import PaperIPMMRunOwner

/-! The actual simultaneous BIP badness witness. A jointly consistent
partial extension is represented by one genuine full completion H. Each
selected child individually has no contained term among the known
edges. Retain only T' = T ∩ union(selected terms); form U from genuine
free selected edges. No independence or separation is assumed of an
arbitrary later completion. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

variable {N k l J r s : Nat}

def freeChoice {R : Restriction N k l} (G : Completion R) : Choice N l :=
  fromRestriction G.val ⟨R,G.property⟩

theorem restriction_recovered {R : Restriction N k l} (G : Completion R) : restrictGraph G.val (freeChoice G)=R := by
  exact congrArg (fun X : CompatibleRestrictions G.val l=>X.val) ((restrictionEquiv G.val l).apply_symm_apply ⟨R,G.property⟩)

theorem freeChoice_source {R : Restriction N k l} (G : Completion R) (e : Edge N k) (he:e∈edges G.val) :
    label G.val e∈(freeChoice G).val↔e.src∈R.live e.layer.castSucc := by
  have h:=fixedEdges_exact G.val (freeChoice G) e
  rw [restriction_recovered G] at h
  have h' : e∈fixedEdges G.val (freeChoice G)↔label G.val e∉(freeChoice G).val := by
    simp [fixedEdges,he]
  rw [h'] at h
  simp only [he,true_and] at h
  exact not_iff_not.mp h

theorem fixed_complete_equal {R : Restriction N k l} (G H : Completion R) :
    fixedEdges G.val (freeChoice G)=fixedEdges H.val (freeChoice H) := by
  ext e
  rw [fixedEdges_exact,fixedEdges_exact,restriction_recovered G,restriction_recovered H]
  constructor <;> rintro ⟨he,hnot⟩
  · rw [mem_edges] at he ⊢
    exact ⟨(H.property e.layer ⟨e.src,hnot⟩).trans ((G.property e.layer ⟨e.src,hnot⟩).symm.trans he),hnot⟩
  · rw [mem_edges] at he ⊢
    exact ⟨(G.property e.layer ⟨e.src,hnot⟩).trans ((H.property e.layer ⟨e.src,hnot⟩).symm.trans he),hnot⟩

theorem present_free_dst {R : Restriction N k l} (G : Completion R) (e : Edge N k)
    (he:e∈edges G.val) (hf:e.src∈R.live e.layer.castSucc) : e.dst∈R.live e.layer.succ := by
  have h:=no_crossing R G e.layer e.src
  have he':= (mem_edges _ _).mp he
  rw [←he'];exact h.mpr hf

theorem termUnion_mem (C : Fin s→Term N k) (e : Edge N k) : e∈termUnion C↔∃ i,e∈C i := by
  simp [termUnion]

structure BadData (R : Restriction N k l) (F : Family N k J) (s r : Nat) where
  H : Completion R
  T : Finset (Edge N k)
  C : Fin s→Term N k
  tag : Fin s→Fin J
  member : ∀ i,C i∈F (tag i)
  present : ∀ i,Contained (edges H.val) (C i)
  retained : T⊆edges H.val
  width : ∀ j t,t∈F j→t.length≤r
  nontrivial : ∀ i t,t∈F (tag i)→¬Contained (fixedEdges H.val (freeChoice H)∪T) t
  independent : WitnessIndependent H.val (freeChoice H) T C

variable {R : Restriction N k l} {F : Family N k J}

def retainedCore (B : BadData R F s r) : Finset (Edge N k) := B.T∩termUnion B.C

def freeUnion (B : BadData R F s r) : Finset (FreeEdge R) :=
  Finset.univ.filter (fun e=>e.val∈termUnion B.C)

theorem core_count (B : BadData R F s r) : (retainedCore B).card≤r*s :=
  (Finset.card_le_card Finset.inter_subset_right).trans (termUnion_bound _ (fun i=>B.width _ _ (B.member i)))

theorem freeUnion_count (B : BadData R F s r) : (freeUnion B).card≤r*s := by
  rw [←originalU_card R]
  have h : originalU R (freeUnion B)⊆termUnion B.C := by
    intro e he
    obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp he
    exact (Finset.mem_filter.mp ha).2
  exact (Finset.card_le_card h).trans (termUnion_bound _ (fun i=>B.width _ _ (B.member i)))

theorem freeUnion_present (B : BadData R F s r) : relabelU R (freeUnion B)⊆edges (residualGraph R B.H) := by
  apply (relabelU_present R B.H _).mp
  intro e he
  obtain ⟨i,hi⟩:=(termUnion_mem B.C e.val).mp (Finset.mem_filter.mp he).2
  exact (mem_edges _ _).mp (B.present i e.val hi)

theorem original_freeUnion_mem (B : BadData R F s r) (e : Edge N k) (he:e∈termUnion B.C) :
    e∈originalU R (freeUnion B)↔e.src∈R.live e.layer.castSucc := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp h
    exact x.property.1
  · intro h
    obtain ⟨i,hi⟩:=(termUnion_mem B.C e).mp he
    let x:FreeEdge R:=⟨e,h,present_free_dst B.H e (B.present i e hi) h⟩
    exact (originalU_member R (freeUnion B) x).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)

theorem original_freeUnion_term (B : BadData R F s r) (e : Edge N k) (he:e∈originalU R (freeUnion B)) : ∃ i,e∈B.C i := by
  obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp he
  exact (termUnion_mem _ _).mp (Finset.mem_filter.mp hx).2

/-- Removing unused retained edges cannot create an independent-tag
violation on selected edges: every retained selected edge survives the
intersection; intervening retained edges are only removed. -/
theorem core_independent (B : BadData R F s r) : WitnessIndependent B.H.val (freeChoice B.H) (retainedCore B) B.C := by
  intro i j e f he hf hue huf hl ho hknown
  have he' : e∈termUnion B.C := (termUnion_mem _ _).mpr ⟨i,he⟩
  have hf' : f∈termUnion B.C := (termUnion_mem _ _).mpr ⟨j,hf⟩
  refine B.independent i j e f he hf ⟨fun h=>hue.1 (Finset.mem_inter.mpr ⟨h,he'⟩),hue.2⟩
    ⟨fun h=>huf.1 (Finset.mem_inter.mpr ⟨h,hf'⟩),huf.2⟩ hl ho ?_
  intro a ha hb
  exact (Finset.mem_inter.mp (hknown a ha hb)).1

/-- All selected edges of the actual original full graph completion are
present in every considered encoding: fixed edges are frozen; free edges
are supplied by the actual separated-run encoding. -/
theorem selected_present_encoded (B : BadData R F s r) (G : LocalEncodings R B.H (freeUnion B)) :
    ∀ i,Contained (edges G.val.val) (B.C i) := by
  intro i e he
  have hH:=B.present i e he
  by_cases h:e.src∈R.live e.layer.castSucc
  · let x : FreeEdge R:=⟨e,h,present_free_dst B.H e hH h⟩
    have hm : x∈freeUnion B:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,(termUnion_mem _ _).mpr ⟨i,he⟩⟩
    exact (mem_edges _ _).mpr (G.property.1 x hm)
  · have hf : e∈fixedEdges B.H.val (freeChoice B.H) := by
      rw [fixedEdges_exact,restriction_recovered B.H];exact ⟨hH,h⟩
    rw [fixed_complete_equal B.H G.val] at hf
    exact (Finset.mem_filter.mp hf).1

#print axioms restriction_recovered
#print axioms freeChoice_source
#print axioms fixed_complete_equal
#print axioms present_free_dst
#print axioms termUnion_mem
#print axioms core_count
#print axioms freeUnion_count
#print axioms freeUnion_present
#print axioms original_freeUnion_mem
#print axioms original_freeUnion_term
#print axioms core_independent
#print axioms selected_present_encoded
end
end PaperI.PMM
