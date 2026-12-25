import PaperIPMMEdges

/-! Simultaneous BIP decoder of removed full paths: actual terms use a
fixed ordered DNF family independent of the graph/restriction. The only
structural premise here (to be derived from separated components) says
outside-retained edges on a free complete path come from at most one of
the selected terms. Per-child nontriviality is explicit. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

abbrev Term (N k : Nat) := List (Edge N k)
abbrev DNF (N k : Nat) := List (Term N k)
abbrev Family (N k J : Nat) := Fin J→DNF N k

def Contained {N k : Nat} (V : Finset (Edge N k)) (t : Term N k) : Prop := ∀ e∈t,e∈V

def firstTerm {N k : Nat} (V : Finset (Edge N k)) (f : DNF N k) : Option (Term N k) :=
  f.find? fun t=>decide (Contained V t)

theorem firstTerm_sound {N k : Nat} (V : Finset (Edge N k)) (f : DNF N k) (t : Term N k)
    (h:firstTerm V f=some t) : t∈f ∧ Contained V t := by
  unfold firstTerm at h
  refine ⟨List.mem_of_find?_eq_some h,?_⟩
  have ht := List.find?_some (p:=fun u=>decide (Contained V u)) h
  exact of_decide_eq_true ht

theorem firstTerm_exists {N k : Nat} (V : Finset (Edge N k)) (f : DNF N k) (t : Term N k)
    (hm:t∈f) (hc:Contained V t) : ∃ u,firstTerm V f=some u := by
  cases h:firstTerm V f with
  | some u=>exact ⟨u,rfl⟩
  | none=>
    have hh := (List.find?_eq_none.mp h) _ hm
    exact (hh (decide_eq_true hc)).elim

variable {N k l J r s : Nat}

/-- These are finite encoding-certificate premises, not probabilistic
assumptions. Nontriviality is tagged by the individual selected child. -/
structure DecoderWitness (G : Graph N k) (S : Choice N l) (T : Finset (Edge N k)) (F : Family N k J) (s r : Nat) where
  selected : Fin s→Term N k
  tag : Fin s→Fin J
  member : ∀ i,selected i∈F (tag i)
  present : ∀ i,Contained (edges G) (selected i)
  retained : T⊆edges G
  width : ∀ j t,t∈F j→t.length≤r
  nontrivial : ∀ i t,t∈F (tag i)→¬Contained (fixedEdges G S∪T) t
  separated : ∀ (i j : Fin s) (e f : Edge N k),e∈selected i→f∈selected j→e∉T→f∉T→
    label G e∈S.val→label G e=label G f→i=j

variable {G : Graph N k} {S : Choice N l} {T : Finset (Edge N k)} {F : Family N k J}

/-- The exact reason a selected term is destroyed is a nonretained edge
on one of the recovered labels. -/
theorem dead_has_recovered (W : DecoderWitness G S T F s r) (D : Finset (Fin N)) (i : Fin s)
    (h:¬Contained (visible G T D) (W.selected i)) :
    ∃ e∈W.selected i,e∉T ∧ label G e∈D := by
  unfold Contained at h
  push_neg at h
  obtain ⟨e,he,hv⟩:=h
  have hg:=W.present i e he
  simp only [visible,Finset.mem_filter,hg,true_and,not_or,not_not] at hv
  exact ⟨e,he,hv.2,hv.1⟩

def dead (W : DecoderWitness G S T F s r) (D : Finset (Fin N)) : Finset (Fin s) :=
  Finset.univ.filter fun i=>¬Contained (visible G T D) (W.selected i)

theorem dead_membership (W : DecoderWitness G S T F s r) (D : Finset (Fin N)) (i : Fin s) :
    i∈dead W D↔¬Contained (visible G T D) (W.selected i) := by simp [dead]

def deadEdge (W : DecoderWitness G S T F s r) (D : Finset (Fin N)) (i : dead W D) : Edge N k :=
  Classical.choose (dead_has_recovered W D i.val ((dead_membership W D i.val).mp i.property))

theorem deadEdge_spec (W : DecoderWitness G S T F s r) (D : Finset (Fin N)) (i : dead W D) :
    deadEdge W D i∈W.selected i.val ∧ deadEdge W D i∉T ∧ label G (deadEdge W D i)∈D :=
  Classical.choose_spec (dead_has_recovered W D i.val ((dead_membership W D i.val).mp i.property))

/-- Since each recovered distinct free path destroys at most one selected
term, the dead-term count is no larger than the recovered-path count.
The proof sends a dead term to a chosen actual destroyed edge label. -/
theorem dead_count (W : DecoderWitness G S T F s r) (D : Finset (Fin N)) (hD:D⊆S.val) :
    (dead W D).card≤D.card := by
  let f : dead W D→D := fun i=>⟨label G (deadEdge W D i),(deadEdge_spec W D i).2.2⟩
  apply Finset.card_le_card_of_injective (f:=f)
  intro i j hij
  apply Subtype.ext
  have hi:=deadEdge_spec W D i
  have hj:=deadEdge_spec W D j
  exact W.separated i.val j.val _ _ hi.1 hj.1 hi.2.1 hj.2.1 (hD hi.2.2) (congrArg Subtype.val hij)

theorem surviving_term (W : DecoderWitness G S T F s r) (D : Finset (Fin N)) (hD:D⊆S.val) (hsize:D.card<s) :
    ∃ i,Contained (visible G T D) (W.selected i) := by
  by_contra! h
  have he : dead W D=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i;exact (dead_membership W D i).mpr (h i)
  have hh:=dead_count W D hD
  rw [he,Finset.card_univ,Fintype.card_fin] at hh
  omega

/-- One decoder message encodes only child label, position of an edge
of the first contained term, and retained layer list on that label. -/
structure Message (J r k : Nat) where
  child : Fin J
  pos : Fin r
  keep : Finset (Fin k)
  deriving DecidableEq, Fintype

def findEdge (F : Family N k J) (V : Finset (Edge N k)) (m : Message J r k) : Option (Edge N k) :=
  (firstTerm V (F m.child)).bind fun c=>c[m.pos.val]?

def decodeOne (G : Graph N k) (F : Family N k J) (V : Finset (Edge N k)) (m : Message J r k) :
    Option (Fin N × Finset (Edge N k)) := do
  let e←findEdge F V m
  let z:=label G e
  pure (z,deletePath G V z m.keep)

/-- Recover a genuinely new free label by selecting the surviving child's
first contained term (not necessarily the selected witness itself).
The individual child nontriviality ensures that term has an unknown edge. -/
theorem decoder_step (W : DecoderWitness G S T F s r) (D : Finset (Fin N)) (hD:D⊆S.val) (hsize:D.card<s) :
    ∃ m : Message J r k,∃ z : Fin N,z∈S.val ∧ z∉D ∧ m.keep=keptLayers G T z ∧
      decodeOne G F (visible G T D) m=some (z,visible G T (insert z D)) := by
  obtain ⟨i,hi⟩:=surviving_term W D hD hsize
  obtain ⟨c,hc⟩:=firstTerm_exists (visible G T D) (F (W.tag i)) (W.selected i) (W.member i) hi
  have hgood:=firstTerm_sound _ _ _ hc
  have hnon:=W.nontrivial i c hgood.1
  unfold Contained at hnon
  push_neg at hnon
  obtain ⟨e,he,hnot⟩:=hnon
  have hv:=hgood.2 e he
  have h0 : e∈edges G := (Finset.mem_filter.mp hv).1
  have h1 : e∉T := fun h=>hnot (Finset.mem_union_right _ h)
  have h2 : label G e∈S.val := by
    by_contra hh
    exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h0,hh⟩))
  have h3 : label G e∉D := by
    exact ((Finset.mem_filter.mp hv).2).resolve_right h1
  obtain ⟨x,hx,hxe⟩:=List.mem_iff_getElem.mp he
  have hx' : x<r := hx.trans_le (W.width _ _ hgood.1)
  let z:=label G e
  let m : Message J r k:=⟨W.tag i,⟨x,hx'⟩,keptLayers G T z⟩
  refine ⟨m,z,h2,h3,rfl,?_⟩
  have hfind : findEdge F (visible G T D) m=some e := by
    unfold findEdge m
    dsimp only
    rw [hc]
    simpa [List.getElem?_eq_getElem hx] using hxe
  simp [decodeOne,hfind,m,z,visible_step]

#print axioms firstTerm_sound
#print axioms firstTerm_exists
#print axioms dead_has_recovered
#print axioms dead_membership
#print axioms deadEdge_spec
#print axioms dead_count
#print axioms surviving_term
#print axioms decoder_step
end
end PaperI.PMM
