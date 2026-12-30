import Std
namespace ATG.GradedTruth2484
universe u
inductive Prenex (α : Type u) : Type u where
  | atom : (List α → Prop) → Prenex α
  | ex : Prenex α → Prenex α
  | all : Prenex α → Prenex α
def depth {α : Type u} : Prenex α → Nat
  | .atom _ => 0
  | .ex p => depth p + 1
  | .all p => depth p + 1
def prior {α : Type u} (grade : Nat → α → Prop) (i : Nat) (env : List α) : Prop :=
  ∀ a ∈ env, grade i a
def InCut {α : Type u} (grade : Nat → α → Prop) (x : α) : Prop :=
  ∃ i, grade i x
def cutTruth {α : Type u} (grade : Nat → α → Prop) : Prenex α → List α → Prop
  | .atom q, e => q e
  | .ex p, e => ∃ x, InCut grade x ∧ cutTruth grade p (x::e)
  | .all p, e => ∀ x, InCut grade x → cutTruth grade p (x::e)
def boundedTruth {α : Type u} (grade : Nat → α → Prop) :
    Prenex α → List Nat → List α → Prop
  | .atom q, _, e => q e
  | .ex _, [], _ => False
  | .all _, [], _ => False
  | .ex p, i::is, e => ∃ x, grade i x ∧ boundedTruth grade p is (x::e)
  | .all p, i::is, e => ∀ x, grade i x → boundedTruth grade p is (x::e)
def increasingAfter (i : Nat) : List Nat → Prop
  | [] => True
  | j::js => i<j ∧ increasingAfter j js
def fresh (i : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => (i+1)::fresh (i+1) k
theorem fresh_length (i k : Nat) : (fresh i k).length=k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [fresh,ih]
theorem fresh_increasing (i k : Nat) : increasingAfter i (fresh i k) := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih => exact ⟨by omega,ih (i+1)⟩
def MonotoneGrade {α : Type u} (grade : Nat → α → Prop) : Prop :=
  ∀ i j, i≤j → ∀ a, grade i a → grade j a
def SubformulaClosed {α : Type u} (allowed : Prenex α→Prop) : Prop :=
  (∀ p, allowed (.ex p) → allowed p) ∧ (∀ p, allowed (.all p) → allowed p)
def Homogeneous {α : Type u} (grade : Nat → α → Prop) (allowed : Prenex α→Prop) : Prop :=
  ∀ (p : Prenex α), allowed p → ∀ (i : Nat) (env : List α), prior grade i env →
  ∀ L R, increasingAfter i L → increasingAfter i R →
    L.length=depth p → R.length=depth p →
    (boundedTruth grade p L env ↔ boundedTruth grade p R env)
theorem prior_up {α : Type u} {grade : Nat → α → Prop}
    (mono : MonotoneGrade grade) {i j : Nat} (hij : i≤j)
    {env : List α} (hp : prior grade i env) : prior grade j env :=
  fun a ha => mono i j hij a (hp a ha)
theorem prior_cons {α : Type u} {grade : Nat→α→Prop} {i : Nat} {env : List α}
    {a : α} (ha : grade i a) (he : prior grade i env) :
    prior grade i (a::env) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ha
  · exact he x hx
theorem graded_truth {α : Type u} {grade : Nat→α→Prop}
    (mono : MonotoneGrade grade) {allowed : Prenex α→Prop}
    (closed : SubformulaClosed allowed) (hom : Homogeneous grade allowed)
    (p : Prenex α) (ha : allowed p) (i : Nat) (env : List α) (hp : prior grade i env)
    (L : List Nat) (hL : increasingAfter i L) (hn : L.length=depth p) :
    cutTruth grade p env ↔ boundedTruth grade p L env := by
  induction p generalizing i env L with
  | atom q => rfl
  | ex p ih =>
    cases L with
    | nil => simp [depth] at hn
    | cons j js =>
      have hj : i<j:=hL.1
      have htail : increasingAfter j js:=hL.2
      have hlen : js.length=depth p:=by simp [depth] at hn;exact hn
      constructor
      · rintro ⟨x,⟨s,hs⟩,hx⟩
        let K:=max i s+1
        let tail:=fresh K (depth p)
        have hiK:i<K:=by dsimp [K];omega
        have hsK:s≤K:=by dsimp [K];omega
        have ht:increasingAfter K tail:=fresh_increasing _ _
        have hnt:tail.length=depth p:=fresh_length _ _
        have henv:prior grade K (x::env):=
          prior_cons (mono s K hsK x hs) (prior_up mono (by omega : i≤K) hp)
        have ht' : boundedTruth grade p tail (x::env):=(ih (closed.1 p ha) K (x::env) henv tail ht hnt).mp hx
        have hs' : boundedTruth grade (.ex p) (K::tail) env:=⟨x,mono s K hsK x hs,ht'⟩
        exact (hom (.ex p) ha i env hp (K::tail) (j::js)
          ⟨hiK,ht⟩ hL (by simp [depth,hnt]) hn).mp hs'
      · rintro ⟨x,hx,htruth⟩
        have henv:prior grade j (x::env):=prior_cons hx (prior_up mono (by omega : i≤j) hp)
        exact ⟨x,⟨j,hx⟩,(ih (closed.1 p ha) j (x::env) henv js htail hlen).mpr htruth⟩
  | all p ih =>
    cases L with
    | nil => simp [depth] at hn
    | cons j js =>
      have hj : i<j:=hL.1
      have htail : increasingAfter j js:=hL.2
      have hlen : js.length=depth p:=by simp [depth] at hn;exact hn
      constructor
      · intro hx x hxj
        have henv:prior grade j (x::env):=prior_cons hxj (prior_up mono (by omega : i≤j) hp)
        exact (ih (closed.2 p ha) j (x::env) henv js htail hlen).mp (hx x ⟨j,hxj⟩)
      · rintro hx x ⟨s,hs⟩
        let K:=max i s+1
        let tail:=fresh K (depth p)
        have hiK:i<K:=by dsimp [K];omega
        have hsK:s≤K:=by dsimp [K];omega
        have ht:increasingAfter K tail:=fresh_increasing _ _
        have hnt:tail.length=depth p:=fresh_length _ _
        have henv:prior grade K (x::env):=
          prior_cons (mono s K hsK x hs) (prior_up mono (by omega : i≤K) hp)
        have htruth : boundedTruth grade (.all p) (K::tail) env:=
          (hom (.all p) ha i env hp (j::js) (K::tail) hL
            ⟨hiK,ht⟩ hn (by simp [depth,hnt])).mp hx
        exact (ih (closed.2 p ha) K (x::env) henv tail ht hnt).mpr (htruth x (mono s K hsK x hs))
theorem inductive_interval {α : Type u} (zero : α) (succ : α→α)
    (le : α→α→Prop) (lt : α→α→Prop) (I P Q : α→Prop)
    (s : α) (hs : I s) (hz : I zero)
    (hdown : ∀ x,le x s→I x)
    (h0 : le zero s)
    (hpred : ∀ x,le x s→x≠zero→∃ y,le y s ∧ lt y x ∧ succ y=x)
    (hrefl : ∀ x,le x s→(P x↔Q x))
    (hbase : P zero)
    (hstep : ∀ x,I x→P x→P (succ x))
    (hleast : ¬Q s→∃ x,le x s ∧ ¬Q x ∧ ∀ y,lt y x→Q y)
    (hss : le s s) : P s := by
  by_cases h : P s
  · exact h
  · have hQ : ¬Q s := fun hq=>h ((hrefl s hss).mpr hq)
    obtain ⟨x,hxs,hx,hleastx⟩:=hleast hQ
    have hx0:x≠zero:=by intro he;subst x;exact hx ((hrefl zero h0).mp hbase)
    obtain ⟨y,hys,hyx,he⟩:=hpred x hxs hx0
    have hyP : P y:=(hrefl y hys).mpr (hleastx y hyx)
    have hxP := hstep y (hdown y hys) hyP
    rw [he] at hxP
    exact False.elim (hx ((hrefl x hxs).mp hxP))
#print axioms fresh_length
#print axioms fresh_increasing
#print axioms graded_truth
#print axioms inductive_interval
end ATG.GradedTruth2484
