import Std
namespace C1193

theorem nodupSubsetLen {A : Type} [BEq A] [LawfulBEq A]
    (xs ys : List A) (hn : xs.Nodup) (hs : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha : a ∈ ys := hs (by simp)
    have hna := (List.nodup_cons.mp hn).1
    have hsub : xs ⊆ ys.erase a := by
      intro z hz
      have hza : z ≠ a := by
        intro eq
        subst z
        exact hna hz
      exact (List.mem_erase_of_ne hza).mpr (hs (by simp [hz]))
    have h := ih (ys.erase a) (List.nodup_cons.mp hn).2 hsub
    rw [List.length_erase_of_mem ha] at h
    have hp : ys.length > 0 := by
      apply List.ne_nil_iff_length_pos.mp
      intro e
      rw [e] at ha
      simp at ha
    simp
    omega

theorem mapNodupLocal {A B : Type} (xs : List A) (f : A → B)
    (hn : xs.Nodup)
    (hi : ∀ x, x ∈ xs → ∀ y, y ∈ xs → x ≠ y → f x ≠ f y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      have hyne : y ≠ a := by
        intro e
        subst y
        exact (List.nodup_cons.mp hn).1 hy
      exact hi y (by simp [hy]) a (by simp) hyne he
    · apply ih (List.nodup_cons.mp hn).2
      intro x hx y hy hne
      exact hi x (by simp [hx]) y (by simp [hy]) hne

theorem coverPair {A : Type} [BEq A] [LawfulBEq A]
    (xs S : List A) (N : A → A → Prop)
    (hn : xs.Nodup) (hlt : S.length < xs.length)
    (cover : ∀ x, x ∈ xs → ∃ z, z ∈ S ∧ N x z) :
    ∃ x, x ∈ xs ∧ ∃ y, y ∈ xs ∧ x ≠ y ∧ ∃ z, N x z ∧ N y z := by
  classical
  let f : A → A := fun x =>
    if h : x ∈ xs then Classical.choose (cover x h) else x
  have hf : ∀ x, x ∈ xs → f x ∈ S ∧ N x (f x) := by
    intro x hx
    simpa [f,hx] using Classical.choose_spec (cover x hx)
  apply Classical.byContradiction
  intro hno
  have hinj : ∀ x, x ∈ xs → ∀ y, y ∈ xs → x ≠ y → f x ≠ f y := by
    intro x hx y hy hne heq
    apply hno
    refine ⟨x,hx,y,hy,hne,f x,(hf x hx).2,?_⟩
    rw [heq]
    exact (hf y hy).2
  have hmap := mapNodupLocal xs f hn hinj
  have hsub : xs.map f ⊆ S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact (hf x hx).1
  have hle := nodupSubsetLen (xs.map f) S hmap hsub
  simp at hle
  omega

theorem uniqueMinCouples {A : Type} (N : A → A → Prop)
    (step : A → A) (rank : A → Nat)
    (hs : ∀ x, N x (step x))
    (min : ∀ x z, N x z → rank (step x) ≤ rank z)
    (x y z : A) (hx : N x z) (hy : N y z)
    (unique : ∀ u, (N x u ∨ N y u) → u ≠ z → rank z < rank u) :
    step x = step y := by
  have hxz : step x = z := by
    apply Classical.byContradiction
    intro hne
    exact (Nat.not_lt_of_ge (min x z hx)) (unique _ (Or.inl (hs x)) hne)
  have hyz : step y = z := by
    apply Classical.byContradiction
    intro hne
    exact (Nat.not_lt_of_ge (min y z hy)) (unique _ (Or.inr (hs y)) hne)
  exact hxz.trans hyz.symm

def chain {A : Type} : List (A → A) → A → A
| [], a => a
| f :: fs, a => chain fs (f a)

theorem equalRemains {A : Type} (fs : List (A → A)) (x y : A)
    (h : x = y) : chain fs x = chain fs y := by rw [h]

theorem commonListBound {A : Type} (L : A → List A) (s w : A)
    (common : ∀ v, s ∈ L v) :
    s ∈ L w ∧ (∀ u, (∀ v, v ∈ L w → u ∈ L v) → u ∈ L s) := by
  exact ⟨common w,fun u hu => hu s (common w)⟩

-- Soundness of the losing certificate, even with an arbitrary random tape.
theorem loserSound {A : Type} (Positive : A → Prop)
    (GoodOutput : A → Prop) (y : A)
    (outputSound : ∀ z, GoodOutput z → z = y → Positive y)
    (nonempty : ∃ z, GoodOutput z)
    (loses : ∀ z, GoodOutput z → z = y) : Positive y := by
  obtain ⟨z,hz⟩ := nonempty
  exact outputSound z hz (loses z hz)

theorem hashIsolationCount (Q M : Nat) (hq : 0 < Q)
    (hlo : 4*Q ≤ M) (hhi : M < 8*Q) :
    M*M ≤ 16*Q*(M-(2*Q-1)) := by
  have hhalf : M ≤ 2*(M-(2*Q-1)) := by omega
  have h1 : M*M ≤ (8*Q)*M :=
    Nat.mul_le_mul_right M (by omega)
  have h2 : (8*Q)*M ≤ (8*Q)*(2*(M-(2*Q-1))) :=
    Nat.mul_le_mul_left _ hhalf
  have he : (8*Q)*(2*(M-(2*Q-1))) =
      16*Q*(M-(2*Q-1)) := by
    calc
      _ = (8*2)*Q*(M-(2*Q-1)) := by ac_rfl
      _ = _ := rfl
  rw [he] at h2
  exact Nat.le_trans h1 h2

theorem goodCount (total bad mu : Nat) (ht : mu/2 ≤ total)
    (hb : bad ≤ mu/4) : mu/2-mu/4 ≤ total-bad := by omega

#print axioms nodupSubsetLen
#print axioms mapNodupLocal
#print axioms coverPair
#print axioms uniqueMinCouples
#print axioms equalRemains
#print axioms commonListBound
#print axioms loserSound
#print axioms hashIsolationCount
#print axioms goodCount
end C1193
