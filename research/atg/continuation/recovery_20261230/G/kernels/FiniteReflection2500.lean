import GradedTruth2484
namespace ATG.PA2500
open ATG.GradedTruth2484
universe u
def ambientTruth {α : Type u} : Prenex α → List α → Prop
  | .atom p, e => p e
  | .ex p, e => ∃ x, ambientTruth p (x::e)
  | .all p, e => ∀ x, ambientTruth p (x::e)
def ReflectSteps {α : Type u} (grade : Nat→α→Prop)
    (allowed : Prenex α→Prop) (K : Nat) : Prop :=
  (∀ (p : Prenex α), allowed (.ex p) → ∀ i, i<K → ∀ env,
      prior grade i env → (∃ x, ambientTruth p (x::env)) →
      ∃ x, grade (i+1) x ∧ ambientTruth p (x::env)) ∧
  (∀ (p : Prenex α), allowed (.all p) → ∀ i, i<K → ∀ env,
      prior grade i env → (∃ x, ¬ ambientTruth p (x::env)) →
      ∃ x, grade (i+1) x ∧ ¬ ambientTruth p (x::env))
theorem finite_reflection {α : Type u} {grade : Nat→α→Prop}
    (mono : MonotoneGrade grade) {allowed : Prenex α→Prop}
    (closed : SubformulaClosed allowed) {K : Nat}
    (steps : ReflectSteps grade allowed K)
    (p : Prenex α) (ha : allowed p)
    (i : Nat) (env : List α) (hp : prior grade i env)
    (L : List Nat) (hL : increasingAfter i L) (hn : L.length=depth p)
    (hmax : ∀ j ∈ L, j≤K) :
    boundedTruth grade p L env ↔ ambientTruth p env := by
  induction p generalizing i env L with
  | atom q => rfl
  | ex p ih =>
    cases L with
    | nil => simp [depth] at hn
    | cons j js =>
      have hij : i<j := hL.1
      have hjK : j≤K := hmax j (by simp)
      have hip : i<K := by omega
      have hlen : js.length=depth p := by simp [depth] at hn; exact hn
      have htail : ∀ k ∈ js, k≤K := fun k hk => hmax k (List.mem_cons_of_mem j hk)
      have he : ∀ x, grade j x → prior grade j (x::env) :=
        fun x hx => prior_cons hx (prior_up mono (by omega : i≤j) hp)
      constructor
      · rintro ⟨x,hx,hw⟩
        exact ⟨x,(ih (closed.1 p ha) j _ (he x hx) js hL.2 hlen htail).mp hw⟩
      · intro h
        obtain ⟨x,hx,hw⟩ := steps.1 p ha i hip env hp h
        have hxj := mono (i+1) j (by omega) x hx
        exact ⟨x,hxj,(ih (closed.1 p ha) j _ (he x hxj) js hL.2 hlen htail).mpr hw⟩
  | all p ih =>
    cases L with
    | nil => simp [depth] at hn
    | cons j js =>
      have hij : i<j := hL.1
      have hjK : j≤K := hmax j (by simp)
      have hip : i<K := by omega
      have hlen : js.length=depth p := by simp [depth] at hn; exact hn
      have htail : ∀ k ∈ js, k≤K := fun k hk => hmax k (List.mem_cons_of_mem j hk)
      have he : ∀ x, grade j x → prior grade j (x::env) :=
        fun x hx => prior_cons hx (prior_up mono (by omega : i≤j) hp)
      constructor
      · intro h x
        by_cases hx : ambientTruth p (x::env)
        · exact hx
        · obtain ⟨z,hz,hnz⟩ := steps.2 p ha i hip env hp ⟨x,hx⟩
          have hzj := mono (i+1) j (by omega) z hz
          exact False.elim (hnz ((ih (closed.2 p ha) j _ (he z hzj) js hL.2 hlen htail).mp (h z hzj)))
      · intro h x hx
        exact (ih (closed.2 p ha) j _ (he x hx) js hL.2 hlen htail).mpr (h x)
theorem finite_homogeneous_of_collection {α : Type u} {grade : Nat→α→Prop}
    (mono : MonotoneGrade grade) {allowed : Prenex α→Prop}
    (closed : SubformulaClosed allowed) {K : Nat}
    (steps : ReflectSteps grade allowed K)
    (p : Prenex α) (ha : allowed p)
    (i : Nat) (env : List α) (hp : prior grade i env)
    (L R : List Nat) (hL : increasingAfter i L) (hR : increasingAfter i R)
    (hnL : L.length=depth p) (hnR : R.length=depth p)
    (hmaxL : ∀ j ∈ L, j≤K) (hmaxR : ∀ j ∈ R, j≤K) :
    boundedTruth grade p L env ↔ boundedTruth grade p R env :=
  (finite_reflection mono closed steps p ha i env hp L hL hnL hmaxL).trans
    (finite_reflection mono closed steps p ha i env hp R hR hnR hmaxR).symm
#print axioms finite_reflection
#print axioms finite_homogeneous_of_collection
end ATG.PA2500
