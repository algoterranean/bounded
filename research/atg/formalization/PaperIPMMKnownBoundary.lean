import PaperIPMMPartialExtension

/-! Actual known-partial-path components and their exposed directional
boundaries. A consistent unknown edge's source is the last vertex of
its known component; its destination is the first of its other known
component. This yields the two boundary queries used by BIP. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {N k : Nat}
abbrev Vertex (N k : Nat) := Layer k × Fin N

def vertexLabel (H : Graph N k) (v : Vertex N k) : Fin N := (frame H v.1.val).symm v.2

def vertexAt (H : Graph N k) (z : Fin N) (j : Layer k) : Vertex N k := (j,frame H j.val z)

def source (e : Edge N k) : Vertex N k := (e.layer.castSucc,e.src)
def target (e : Edge N k) : Vertex N k := (e.layer.succ,e.dst)

theorem vertexAt_label (H : Graph N k) (z : Fin N) (j : Layer k) : vertexLabel H (vertexAt H z j)=z := by simp [vertexAt,vertexLabel]

theorem vertexAt_recover (H : Graph N k) (v : Vertex N k) : vertexAt H (vertexLabel H v) v.1=v := by simp [vertexAt,vertexLabel]

theorem source_label (H : Graph N k) (e : Edge N k) : vertexLabel H (source e)=label H e := rfl

theorem target_label (H : Graph N k) (e : Edge N k) (he:e∈edges H) : vertexLabel H (target e)=label H e := by
  unfold vertexLabel target label
  have h:= (mem_edges H e).mp he
  change H e.layer e.src=e.dst at h
  rw [Fin.val_succ,frame_step,←h]
  simp

def KnownConnected (H : Graph N k) (E : Finset (Edge N k)) (v w : Vertex N k) : Prop :=
  vertexLabel H v=vertexLabel H w ∧
    ∀ j : Fin k,min v.1.val w.1.val≤j.val→j.val<max v.1.val w.1.val→edgeAt H (vertexLabel H v) j∈E

theorem known_refl (H : Graph N k) (E : Finset (Edge N k)) (v : Vertex N k) : KnownConnected H E v v := by
  refine ⟨rfl,?_⟩;intro j h1 h2;omega

theorem known_symm (H : Graph N k) (E : Finset (Edge N k)) (v w : Vertex N k) :
    KnownConnected H E v w→KnownConnected H E w v := by
  rintro ⟨h,hr⟩
  refine ⟨h.symm,fun j hj1 hj2=>?_⟩
  rw [←h]
  exact hr j (by simpa [Nat.min_comm] using hj1) (by simpa [Nat.max_comm] using hj2)

theorem known_trans (H : Graph N k) (E : Finset (Edge N k)) (v w x : Vertex N k) :
    KnownConnected H E v w→KnownConnected H E w x→KnownConnected H E v x := by
  rintro ⟨h1,hR1⟩ ⟨h2,hR2⟩
  refine ⟨h1.trans h2,fun j hj1 hj2=>?_⟩
  by_cases h : min v.1.val w.1.val≤j.val ∧ j.val<max v.1.val w.1.val
  · exact hR1 _ h.1 h.2
  · rw [h1]
    apply hR2 <;> omega

def knownLayers (H : Graph N k) (E : Finset (Edge N k)) (v : Vertex N k) : Finset (Layer k) :=
  Finset.univ.filter fun j=>KnownConnected H E v (vertexAt H (vertexLabel H v) j)

theorem knownLayers_self (H : Graph N k) (E : Finset (Edge N k)) (v : Vertex N k) : v.1∈knownLayers H E v := by
  simp [knownLayers,vertexAt_recover,known_refl]

def knownLow (H : Graph N k) (E : Finset (Edge N k)) (v : Vertex N k) : Layer k :=
  (knownLayers H E v).min' ⟨v.1,knownLayers_self H E v⟩
def knownHigh (H : Graph N k) (E : Finset (Edge N k)) (v : Vertex N k) : Layer k :=
  (knownLayers H E v).max' ⟨v.1,knownLayers_self H E v⟩

theorem low_le_self (H : Graph N k) (E : Finset (Edge N k)) (v : Vertex N k) : knownLow H E v≤v.1 :=
  Finset.min'_le _ _ (knownLayers_self H E v)
theorem high_ge_self (H : Graph N k) (E : Finset (Edge N k)) (v : Vertex N k) : v.1≤knownHigh H E v :=
  Finset.le_max' _ _ (knownLayers_self H E v)

theorem knownLayers_agree (H : Graph N k) (E : Finset (Edge N k)) (v w : Vertex N k) (h:KnownConnected H E v w) :
    knownLayers H E v=knownLayers H E w := by
  ext j
  simp only [knownLayers,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [←h.1]
  constructor
  · exact known_trans H E w v _ (known_symm H E v w h)
  · exact known_trans H E v w _ h

theorem knownLow_agree (H : Graph N k) (E : Finset (Edge N k)) (v w : Vertex N k) (h:KnownConnected H E v w) : knownLow H E v=knownLow H E w := by
  unfold knownLow
  congr 1
  exact knownLayers_agree H E v w h

theorem knownHigh_agree (H : Graph N k) (E : Finset (Edge N k)) (v w : Vertex N k) (h:KnownConnected H E v w) : knownHigh H E v=knownHigh H E w := by
  unfold knownHigh
  congr 1
  exact knownLayers_agree H E v w h

/-- An unknown actual edge has no known extension past its source. -/
theorem unknown_source_high (H : Graph N k) (E : Finset (Edge N k)) (e : Edge N k) (he:e∈edges H) (hn:e∉E) :
    knownHigh H E (source e)=e.layer.castSucc := by
  have h1:=high_ge_self H E (source e)
  apply le_antisymm _ h1
  by_contra! hh
  have hm : knownHigh H E (source e)∈knownLayers H E (source e) := Finset.max'_mem _ _
  have hc := (Finset.mem_filter.mp hm).2
  have h : edgeAt H (vertexLabel H (source e)) e.layer∈E := hc.2 e.layer (by simp [source]) (by
    change e.layer.val<max (source e).1.val (knownHigh H E (source e)).val
    change e.layer.val<(knownHigh H E (source e)).val at hh
    omega)
  rw [source_label,edgeAt_recover H e he] at h
  contradiction

/-- An unknown actual edge has no known predecessor before its target. -/
theorem unknown_target_low (H : Graph N k) (E : Finset (Edge N k)) (e : Edge N k) (he:e∈edges H) (hn:e∉E) :
    knownLow H E (target e)=e.layer.succ := by
  have h1:=low_le_self H E (target e)
  apply le_antisymm h1 _
  by_contra! hh
  have hm : knownLow H E (target e)∈knownLayers H E (target e) := Finset.min'_mem _ _
  have hc := (Finset.mem_filter.mp hm).2
  have h : edgeAt H (vertexLabel H (target e)) e.layer∈E := hc.2 e.layer (by
    change min (e.layer.val+1) (knownLow H E (target e)).val≤e.layer.val
    change (knownLow H E (target e)).val<e.layer.val+1 at hh
    omega) (by change e.layer.val<max (e.layer.val+1) (knownLow H E (target e)).val;omega)
  rw [target_label H e he,edgeAt_recover H e he] at h
  contradiction

inductive VQuery (N k : Nat) where
  | forward : Fin k→Fin N→VQuery N k
  | backward : Fin k→Fin N→VQuery N k
  deriving DecidableEq, Fintype

def forwardBoundary (H : Graph N k) (E : Finset (Edge N k)) (v : Vertex N k) : Option (VQuery N k) :=
  let j:=knownHigh H E v
  if h:j.val<k then some (.forward ⟨j.val,h⟩ (frame H j.val (vertexLabel H v))) else none

def backwardAt (H : Graph N k) (z : Fin N) (j : Layer k) : Option (VQuery N k) :=
  if h:0<j.val then some (.backward ⟨j.val-1,by omega⟩ (frame H j.val z)) else none

def backwardBoundary (H : Graph N k) (E : Finset (Edge N k)) (v : Vertex N k) : Option (VQuery N k) :=
  backwardAt H (vertexLabel H v) (knownLow H E v)

theorem forwardBoundary_agree (H : Graph N k) (E : Finset (Edge N k)) (v w : Vertex N k) (h:KnownConnected H E v w) :
    forwardBoundary H E v=forwardBoundary H E w := by
  unfold forwardBoundary
  rw [knownHigh_agree H E v w h,h.1]

theorem backwardBoundary_agree (H : Graph N k) (E : Finset (Edge N k)) (v w : Vertex N k) (h:KnownConnected H E v w) :
    backwardBoundary H E v=backwardBoundary H E w := by
  unfold backwardBoundary
  rw [knownLow_agree H E v w h,h.1]

theorem unknown_source_query (H : Graph N k) (E : Finset (Edge N k)) (e : Edge N k) (he:e∈edges H) (hn:e∉E) :
    forwardBoundary H E (source e)=some (.forward e.layer e.src) := by
  unfold forwardBoundary
  rw [unknown_source_high H E e he hn,source_label]
  simp [label,e.layer.isLt]

theorem unknown_target_query (H : Graph N k) (E : Finset (Edge N k)) (e : Edge N k) (he:e∈edges H) (hn:e∉E) :
    backwardBoundary H E (target e)=some (.backward e.layer e.dst) := by
  unfold backwardBoundary
  rw [unknown_target_low H E e he hn]
  simp [backwardAt,vertexLabel,target]

#print axioms vertexAt_label
#print axioms vertexAt_recover
#print axioms source_label
#print axioms target_label
#print axioms known_refl
#print axioms known_symm
#print axioms known_trans
#print axioms knownLayers_self
#print axioms low_le_self
#print axioms high_ge_self
#print axioms knownLayers_agree
#print axioms knownLow_agree
#print axioms knownHigh_agree
#print axioms unknown_source_high
#print axioms unknown_target_low
#print axioms forwardBoundary_agree
#print axioms backwardBoundary_agree
#print axioms unknown_source_query
#print axioms unknown_target_query
end
end PaperI.PMM
