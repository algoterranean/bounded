import Std
namespace Unique3047
variable {F Z H : Type}
def functional (d : List (F × Z)) : Prop :=
  ∀ f z z', (f,z) ∈ d → (f,z') ∈ d → z = z'

theorem append_fresh (d : List (F × Z)) (f : F) (z : Z)
    (old : functional d) (fresh : ∀ t, (f,t) ∉ d) :
    functional ((f,z)::d) := by
  intro g a b ha hb
  simp only [List.mem_cons] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have ha' := congrArg Prod.snd ha
    have hb' := congrArg Prod.snd hb
    exact ha'.trans hb'.symm
  · have eq := congrArg Prod.fst ha
    change g = f at eq
    subst g
    exact False.elim (fresh b hb)
  · have eq := congrArg Prod.fst hb
    change g = f at eq
    subst g
    exact False.elim (fresh a ha)
  · exact old g a b ha hb

theorem unique_accepted (d : List (F × Z)) (accept : F → Z → Prop)
    (confinement : ∀ f z, accept f z → (f,z) ∈ d)
    (uniq : functional d) :
    ∀ f a b, accept f a → accept f b → a = b := by
  intro f a b ha hb
  exact uniq f a b (confinement f a ha) (confinement f b hb)

theorem unique_history_projection (d : List (F × Z)) (path : F → H → Prop)
    (project : H → Z) (choices : H → Z)
    (confined : ∀ f h, path f h → (f,project h) ∈ d)
    (canonical : ∀ f h, path f h → choices h = project h)
    (uniq : functional d) :
    ∀ f a b, path f a → path f b → choices a = choices b := by
  intro f a b ha hb
  rw [canonical f a ha, canonical f b hb]
  exact uniq f (project a) (project b) (confined f a ha) (confined f b hb)

theorem replay_old (old : List (F × Z)) (new : List (F × Z))
    (uniq : functional (old ++ new)) (f : F) (a b : Z)
    (ha : (f,a) ∈ old) (hb : (f,b) ∈ new) : a = b :=
  uniq f a b (List.mem_append_left _ ha) (List.mem_append_right _ hb)

#print axioms append_fresh
#print axioms unique_accepted
#print axioms unique_history_projection
#print axioms replay_old
end Unique3047
