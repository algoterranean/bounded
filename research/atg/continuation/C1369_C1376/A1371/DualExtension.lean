import Std

-- Abstract logical core. Native compiler, compactness and certificate
-- complexity are external mathematical dependencies in NOTE.md.
theorem certified_no_preserves_safety
    {F P W H : Type} (phys no : F → H → Prop)
    (cert : F → P → Prop) (valid : F → W → Prop)
    (negOut : H → P)
    (certified : ∀ f h, phys f h → no f h → cert f (negOut h))
    (sound : ∀ f p w, cert f p → ¬ valid f w) :
    ∀ f w h, phys f h → no f h → ¬ valid f w := by
  intro f w h hp hn
  exact sound f (negOut h) w (certified f h hp hn)

theorem independent_yes_completion
    {F W H Z : Type} (phys yes : F → H → Prop)
    (valid : F → W → Prop) (Q : F → W → Z → Prop)
    (complete : H → W → Z)
    (oldYes : ∀ f h v w, phys f h → yes f h → valid f v → Q f w (complete h v))
    {f : F} {h : H} {v : W} (hp : phys f h) (hy : yes f h) (hv : valid f v) :
    ∀ w, ∃ z, Q f w z := by
  intro w
  exact ⟨complete h v,oldYes f h v w hp hy hv⟩

theorem anchor_transport_excludes_certified_no
    {F W : Type} (valid : F → W → Prop) (no : F → Prop)
    (safe : ∀ f w, no f → ¬ valid f w)
    {anchor f : F} {v : W} (lift : W → W)
    (transport : valid anchor v → valid f (lift v))
    (hv : valid anchor v) : ¬ no f := by
  intro hn
  exact safe f (lift v) hn (transport hv)

theorem joint_transport_negative_reflect
    {Y W V : Type} (valY : Y → W → Prop) (joint : Y → V → Prop)
    (lift : Y → W → V)
    (transport : ∀ y w, valY y w → joint y (lift y w))
    {y : Y} (negativeJoint : ∀ v, ¬ joint y v) : ∀ w, ¬ valY y w := by
  intro w hw
  exact negativeJoint (lift y w) (transport y w hw)

#print axioms certified_no_preserves_safety
#print axioms independent_yes_completion
#print axioms anchor_transport_excludes_certified_no
#print axioms joint_transport_negative_reflect
