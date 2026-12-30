import Std
namespace A2181
theorem relative_anchor_safe {X Y : Type} (F : X → Prop) (A : Y → Prop)
 (decode : X → Y) (transport : ∀ x, F x → A (decode x))
 (omitted : ∀ y, ¬ A y) : ∀ x, ¬ F x := by
 intro x hx
 exact omitted (decode x) (transport x hx)
theorem clausewise_transport {X Y I : Type} (F : X → Prop) (C : I → Y → Prop)
 (decode : X → Y) (h : ∀ i x, F x → C i (decode x))
 (x : X) (hx : F x) : ∀ i, C i (decode x) :=
 fun i => h i x hx
theorem parity_implies_or (a b : Bool) (h : Bool.xor a b = true) :
 (a || b) = true := by cases a <;> cases b <;> simp_all
theorem ambient_safety_obstruction {F C W : Type} (accept : F → C → Prop)
 (valid : F → W → Prop) (safe : ∀ f c w, accept f c → ¬ valid f w)
 (f : F) (w : W) (hw : valid f w) : ¬ ∃ c, accept f c := by
 intro ex
 obtain ⟨c,hc⟩ := ex
 exact safe f c w hc hw
theorem explicit_generator_complete {F C : Type} (eligible : F → Prop)
 (gen : F → C) (accept : F → C → Prop) (h : ∀ f, eligible f → accept f (gen f))
 (f : F) (hf : eligible f) : ∃ c, accept f c := ⟨gen f,h f hf⟩
#print axioms relative_anchor_safe
#print axioms clausewise_transport
#print axioms parity_implies_or
#print axioms ambient_safety_obstruction
#print axioms explicit_generator_complete
end A2181
