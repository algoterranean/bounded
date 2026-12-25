import PaperIPMMKnownBoundary

/-! Known component calculation is independent of the chosen full
completion: all vertices linked by a supplied actual known segment stay
linked, with exactly the same coordinates, in every extension. Hence
boundary queries chosen from any reference completion are honest
queries on the currently known data, not advice about the true graph. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {N k : Nat}

theorem edgeAt_source (H : Graph N k) (z : Fin N) (j : Fin k) : source (edgeAt H z j)=vertexAt H z j.castSucc := rfl

theorem edgeAt_target (H : Graph N k) (z : Fin N) (j : Fin k) : target (edgeAt H z j)=vertexAt H z j.succ := by
  unfold target edgeAt vertexAt
  simp only [Fin.val_succ]
  rw [frame_step]
  rfl

theorem segment_vertex_label (H G : Graph N k) (E : Finset (Edge N k)) (hG:E⊆edges G) (z : Fin N)
    (a b : Layer k) (hab:a.val≤b.val)
    (hseg:∀ i : Fin k,(a.val ≤ i.val) → (i.val < b.val) → edgeAt H z i∈E) :
    vertexLabel G (vertexAt H z a)=vertexLabel G (vertexAt H z b) := by
  have aux : ∀ n : Nat,∀ j : Layer k,j.val=a.val+n→j.val≤b.val→
      vertexLabel G (vertexAt H z a)=vertexLabel G (vertexAt H z j) := by
    intro n
    induction n with
    | zero=>
      intro j hj _
      have : j=a:=Fin.ext (by omega)
      rw [this]
    | succ n ih=>
      intro j hj hjb
      let i:Fin k:=⟨a.val+n,by have:=j.isLt;omega⟩
      have hi:i.val=a.val+n:=rfl
      have hj' : i.succ=j:=Fin.ext (by change i.val+1=j.val;omega)
      have hprev := ih i.castSucc (by exact hi) (by change i.val≤b.val;omega)
      have hjs : i.val+1=j.val := by omega
      have he : edgeAt H z i∈edges G := hG (hseg i (by omega) (by omega))
      rw [←edgeAt_source] at hprev
      rw [←hj',←edgeAt_target]
      exact hprev.trans ((source_label G _).trans (target_label G _ he).symm)
  exact aux (b.val-a.val) b (by omega) le_rfl

theorem connected_transfer (H G : Graph N k) (E : Finset (Edge N k)) (hG:E⊆edges G)
    (v w : Vertex N k) (h:KnownConnected H E v w) : KnownConnected G E v w := by
  have ordered : ∀ v w : Vertex N k,KnownConnected H E v w→v.1.val≤w.1.val→KnownConnected G E v w := by
    intro v w h' ho
    let z:=vertexLabel H v
    have hseg : ∀ i : Fin k,(v.1.val ≤ i.val) → (i.val < w.1.val) → edgeAt H z i∈E := fun i h1 h2=>h'.2 i (by omega) (by omega)
    have he1 : vertexAt H z v.1=v := vertexAt_recover H v
    have he2 : vertexAt H z w.1=w := by rw [show z=vertexLabel H w from h'.1];exact vertexAt_recover H w
    have hl := segment_vertex_label H G E hG z v.1 w.1 ho hseg
    rw [he1,he2] at hl
    refine ⟨hl,?_⟩
    intro i hi1 hi2
    have hi1' : v.1.val ≤ i.val := by omega
    have hi2' : i.val < w.1.val := by omega
    have he := hseg i hi1' hi2'
    have hl' := segment_vertex_label H G E hG z v.1 i.castSucc hi1' (fun j h1 h2=>hseg j h1 (by change (j.val < i.val) at h2;omega))
    rw [he1,←edgeAt_source] at hl'
    rw [source_label] at hl'
    rw [hl']
    change edgeAt G (label G (edgeAt H z i)) (edgeAt H z i).layer∈E
    rw [edgeAt_recover G _ (hG he)]
    exact he
  by_cases ho:v.1.val≤w.1.val
  · exact ordered v w h ho
  · exact known_symm G E w v (ordered w v (known_symm H E v w h) (by omega))

theorem connected_invariant (H G : Graph N k) (E : Finset (Edge N k)) (hH:E⊆edges H) (hG:E⊆edges G)
    (v w : Vertex N k) : KnownConnected H E v w↔KnownConnected G E v w :=
  ⟨connected_transfer H G E hG v w,connected_transfer G H E hH v w⟩

theorem knownLayer_vertex_transfer (H G : Graph N k) (E : Finset (Edge N k)) (hG:E⊆edges G)
    (v : Vertex N k) (j : Layer k) (hj:j∈knownLayers H E v) :
    vertexAt H (vertexLabel H v) j=vertexAt G (vertexLabel G v) j := by
  let w:=vertexAt H (vertexLabel H v) j
  have hc:=connected_transfer H G E hG v w (Finset.mem_filter.mp hj).2
  change w=vertexAt G (vertexLabel G v) w.1
  rw [hc.1,vertexAt_recover]

theorem knownLayers_invariant (H G : Graph N k) (E : Finset (Edge N k)) (hH:E⊆edges H) (hG:E⊆edges G)
    (v : Vertex N k) : knownLayers H E v=knownLayers G E v := by
  ext j
  constructor <;> intro hj
  · apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
    rw [←knownLayer_vertex_transfer H G E hG v j hj]
    exact connected_transfer H G E hG _ _ (Finset.mem_filter.mp hj).2
  · apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
    rw [←knownLayer_vertex_transfer G H E hH v j hj]
    exact connected_transfer G H E hH _ _ (Finset.mem_filter.mp hj).2

theorem forwardBoundary_invariant (H G : Graph N k) (E : Finset (Edge N k)) (hH:E⊆edges H) (hG:E⊆edges G)
    (v : Vertex N k) : forwardBoundary H E v=forwardBoundary G E v := by
  have hh : knownHigh H E v=knownHigh G E v := by unfold knownHigh;congr 1;exact knownLayers_invariant H G E hH hG v
  have hp := congrArg Prod.snd (knownLayer_vertex_transfer H G E hG v (knownHigh H E v) (Finset.max'_mem _ _))
  change frame H (knownHigh H E v).val (vertexLabel H v)=frame G (knownHigh H E v).val (vertexLabel G v) at hp
  unfold forwardBoundary
  by_cases h:(knownHigh H E v).val<k
  · have h' : (knownHigh G E v).val<k := hh ▸ h
    simp only [dif_pos h,dif_pos h']
    apply congrArg some
    congr 1
    · exact Fin.ext (congrArg (fun j : Layer k=>j.val) hh)
    · exact hp.trans (by rw [hh])
  · have h' : ¬(knownHigh G E v).val<k := hh ▸ h
    simp [h,h']

theorem backwardBoundary_invariant (H G : Graph N k) (E : Finset (Edge N k)) (hH:E⊆edges H) (hG:E⊆edges G)
    (v : Vertex N k) : backwardBoundary H E v=backwardBoundary G E v := by
  have hh : knownLow H E v=knownLow G E v := by unfold knownLow;congr 1;exact knownLayers_invariant H G E hH hG v
  have hp := congrArg Prod.snd (knownLayer_vertex_transfer H G E hG v (knownLow H E v) (Finset.min'_mem _ _))
  change frame H (knownLow H E v).val (vertexLabel H v)=frame G (knownLow H E v).val (vertexLabel G v) at hp
  unfold backwardBoundary
  rw [hh] at hp ⊢
  unfold backwardAt
  by_cases h:0<(knownLow G E v).val
  · simp [h,hp]
  · simp [h]

#print axioms edgeAt_source
#print axioms edgeAt_target
#print axioms segment_vertex_label
#print axioms connected_transfer
#print axioms connected_invariant
#print axioms knownLayer_vertex_transfer
#print axioms knownLayers_invariant
#print axioms forwardBoundary_invariant
#print axioms backwardBoundary_invariant
end
end PaperI.PMM
