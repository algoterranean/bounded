import Std
namespace A2077
theorem affine_row_reduce (x y b c : Bool) (h : y = c) :
 (Bool.xor x y = b) ↔ (x = Bool.xor b c) := by
 cases x <;> cases y <;> cases b <;> cases c <;> simp_all [Bool.xor]
theorem projected_candidate {V X P W : Type}
 (valid : V → Prop) (project : V → X) (params : List P) (image : P → X)
 (decode : X → W)
 (cover : ∀ v, valid v → ∃ p, p ∈ params ∧ project v = image p)
 (v : V) (hv : valid v) :
 decode (project v) ∈ params.map (fun p => decode (image p)) := by
  obtain ⟨p,hp,he⟩ := cover v hv
  exact List.mem_map.mpr ⟨p,hp,by rw [he]⟩
theorem unavoidable_transport_menu {V X P W : Type}
 (valid : V → Prop) (good : W → Prop) (project : V → X)
 (params : List P) (image : P → X) (decode : X → W)
 (cover : ∀ v, valid v → ∃ p, p ∈ params ∧ project v = image p)
 (transport : ∀ v, valid v → good (decode (project v)))
 (existsV : ∃ v, valid v) :
 ∃ w, w ∈ params.map (fun p => decode (image p)) ∧ good w := by
  obtain ⟨v,hv⟩ := existsV
  exact ⟨decode (project v),projected_candidate valid project params image decode cover v hv,transport v hv⟩
theorem no_candidate_no_transport {V X P W : Type}
 (valid : V → Prop) (good : W → Prop) (project : V → X)
 (params : List P) (image : P → X) (decode : X → W)
 (cover : ∀ v, valid v → ∃ p, p ∈ params ∧ project v = image p)
 (noneGood : ∀ p, p ∈ params → ¬good (decode (image p))) :
 ∀ v, valid v → ¬good (decode (project v)) := by
  intro v hv hg
  obtain ⟨p,hp,he⟩ := cover v hv
  apply noneGood p hp
  rw [← he]
  exact hg
theorem composed_projection {A B C : Type}
 (g : A → B) (f : B → C) (a : A) (b : B) (h : g a = b) :
 (f ∘ g) a = f b := by simp [h]
def sumset (op : V → V → V) (a b : List V) : List V :=
 a.flatMap (fun x => b.map (op x))
theorem sumset_pair {V : Type} (op : V → V → V) (a b : List V)
 (x y : V) (hx : x ∈ a) (hy : y ∈ b) :
 op x y ∈ sumset op a b := by
  unfold sumset
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
theorem translation_injective {V : Type} (op : V → V → V)
 (undo : V → V → V) (h : ∀ x y, undo (op x y) y = x) (y : V)
 (a b : V) (he : op a y = op b y) : a = b := by
  rw [← h a y,← h b y,he]
theorem mixed_product_contains {V : Type} (op : V → V → V)
 (a b : List V) (x y : V) (hx : x ∈ a) (hy : y ∈ b)
 (offset : V) :
 op (op x y) offset ∈ sumset op (sumset op a b) [offset] := by
  exact sumset_pair op (sumset op a b) [offset] (op x y) offset
    (sumset_pair op a b x y hx hy) (by simp)
#print axioms affine_row_reduce
#print axioms projected_candidate
#print axioms unavoidable_transport_menu
#print axioms no_candidate_no_transport
#print axioms composed_projection
#print axioms sumset_pair
#print axioms translation_injective
#print axioms mixed_product_contains
end A2077
