import Std
namespace C1197

def count {A : Type} (xs : List A) (p : A → Bool) : Nat :=
  (xs.map (fun x => if p x then 1 else 0)).sum

theorem countSplit {A : Type} (xs : List A) (p q : A → Bool) :
    count xs p = count xs (fun x => p x && q x) +
                 count xs (fun x => p x && !q x) := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp [count,hp,hq] at * <;> omega

theorem countMono {A : Type} (xs : List A) (p q : A → Bool)
    (h : ∀ x, p x = true → q x = true) : count xs p ≤ count xs q := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    cases hp : p a with
    | false =>
      cases hq : q a <;> simp [count,hp,hq] at * <;> omega
    | true =>
      have hq : q a = true := h a hp
      simp [count,hp,hq] at *
      omega

theorem countUnionLe {A : Type} (xs : List A) (p q : A → Bool) :
    count xs (fun x => p x || q x) ≤ count xs p + count xs q := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp [count,hp,hq] at * <;> omega

def badUnion {A : Type} : List (A → Bool) → A → Bool
| [], _ => false
| p::ps, x => p x || badUnion ps x

theorem multiUnionLe {A : Type} (xs : List A) (ps : List (A → Bool)) :
    count xs (badUnion ps) ≤ (ps.map (count xs)).sum := by
  induction ps with
  | nil =>
    change count xs (fun _ => false) ≤ 0
    induction xs with
    | nil => simp [count]
    | cons a xs ih => simpa [count] using ih
  | cons p ps ih =>
    have h := countUnionLe xs p (badUnion ps)
    simp only [badUnion,List.map_cons,List.sum_cons]
    exact Nat.le_trans h (Nat.add_le_add_left ih _)

theorem countPosWitness {A : Type} (xs : List A) (p : A → Bool)
    (h : 0 < count xs p) : ∃ x, x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp [count] at h
  | cons a xs ih =>
    cases hp : p a with
    | true => exact ⟨a,by simp,hp⟩
    | false =>
      have hh : 0 < count xs p := by simpa [count,hp] using h
      obtain ⟨x,hx,hpx⟩ := ih hh
      exact ⟨x,by simp [hx],hpx⟩

theorem denseAvoids {A : Type} (xs : List A) (good : A → Bool)
    (bad : List (A → Bool)) (h : (bad.map (count xs)).sum < count xs good) :
    ∃ x, x ∈ xs ∧ good x = true ∧ badUnion bad x = false := by
  have hu := multiUnionLe xs bad
  have hs := countSplit xs good (badUnion bad)
  have hm : count xs (fun x => good x && badUnion bad x) ≤ count xs (badUnion bad) :=
    countMono _ _ _ (by
      intro x hx
      cases hb : badUnion bad x
      · simp [hb] at hx
      · rfl)
  have hp : 0 < count xs (fun x => good x && !badUnion bad x) := by omega
  obtain ⟨x,hx,hgood⟩ := countPosWitness _ _ hp
  have hg : good x = true := by
    cases he : good x
    · simp [he] at hgood
    · rfl
  have hb : badUnion bad x = false := by
    cases he : badUnion bad x
    · rfl
    · simp [he] at hgood
  exact ⟨x,hx,hg,hb⟩

theorem finiteStageInverse {A : Type} (f : A → A) (y : A)
    (surj : ∀ y, ∃ x, f x = y) : ∃ x, f x = y := surj y

theorem selectorSound {X W C : Type} (Truth : X → Prop)
    (V : X → W → Prop) (R : X → C → Prop)
    (posSound : ∀ F w, V F w → Truth F)
    (negSound : ∀ F c, R F c → ¬Truth F)
    (F : X)
    (d : Bool) (h : d = true ↔ Truth F) :
    (∀ w, V F w → d = true) ∧
    (∀ c, R F c → d = false) := by
  constructor
  · exact fun w hw => h.mpr (posSound _ _ hw)
  · intro c hc
    cases hd : d with
    | false => rfl
    | true => exact False.elim ((negSound _ _ hc) (h.mp hd))

theorem completeTests {X W C : Type} (Truth : X → Prop)
    (V : X → W → Prop) (R : X → C → Prop)
    (posFull : ∀ F, Truth F → ∃ w, V F w)
    (negFull : ∀ F, ¬Truth F → ∃ c, R F c)
    (F : X) (d : Bool)
    (sep : (∀ w, V F w → d=true) ∧ (∀ c, R F c → d=false)) :
    d=true ↔ Truth F := by
  classical
  constructor
  · intro hd
    apply Classical.byContradiction
    intro ht
    obtain ⟨c,hc⟩ := negFull F ht
    have hf := sep.2 c hc
    simp [hd] at hf
  · intro ht
    obtain ⟨w,hw⟩ := posFull F ht
    exact sep.1 w hw

theorem inverseBitSeparator {A I : Type} (f : A → A) (bit : A → I → Bool)
    (inj : Function.Injective f) (y : A) (i : I)
    (x : A) (hx : f x = y) (z : A) (hz : f z = y) :
    bit z i = bit x i := by
  have h : z=x := inj (hz.trans hx.symm)
  rw [h]

theorem noShortHint {A B : Type} (p : List Bool) (x : A) (target : B)
    (encode : List Bool → B) (decode : B → A)
    (valid : A → Prop)
    (hno : ¬valid (decode (encode p)))
    (he : target=encode p) (hx : x=decode target) :
    ¬valid x := by simpa [he,hx] using hno

-- A coherent prefix decision relation suffices with induction on
-- the existential prefix-extension property.
theorem extendTruePrefix (P : List Bool → Prop) (n : Nat)
    (root : P [])
    (step : ∀ w, w.length < n → P w → P (w ++ [false]) ∨ P (w ++ [true])) :
    ∀ i, i ≤ n → ∃ w, w.length=i ∧ P w := by
  intro i hi
  induction i with
  | zero => exact ⟨[],rfl,root⟩
  | succ i ih =>
    obtain ⟨w,hw,hP⟩ := ih (by omega)
    have hlt : w.length < n := by omega
    rcases step w hlt hP with h | h
    · exact ⟨w++[false],by simp [hw],h⟩
    · exact ⟨w++[true],by simp [hw],h⟩

theorem coherentToWitness {A : Type} (P : List Bool → Prop)
    (n : Nat) (root : P [])
    (step : ∀ w, w.length < n → P w → P (w++[false]) ∨ P (w++[true]))
    (decode : List Bool → A) (valid : A → Prop)
    (finish : ∀ w, w.length=n → P w → valid (decode w)) :
    ∃ a, valid a := by
  obtain ⟨w,hw,hP⟩ := extendTruePrefix P n root step n (by omega)
  exact ⟨decode w,finish w hw hP⟩

#print axioms countSplit
#print axioms countMono
#print axioms countUnionLe
#print axioms multiUnionLe
#print axioms countPosWitness
#print axioms denseAvoids
#print axioms finiteStageInverse
#print axioms selectorSound
#print axioms completeTests
#print axioms inverseBitSeparator
#print axioms noShortHint
#print axioms extendTruePrefix
#print axioms coherentToWitness
end C1197
