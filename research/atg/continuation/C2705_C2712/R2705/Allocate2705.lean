import FiniteSwap2705
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
namespace R2705
open R2697 Link Simulation
variable (M : VPVModel.{0})
theorem image_fixed (L : List (Move M)) (x : M.Num)
    (h : ∀ p ∈ L, p.1 ≠ x ∧ p.2 ≠ x) : image M L x = x := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change image M L (swap M p.1 p.2 x) = x
    have hp := h p (by simp)
    rw [swap,if_neg (Ne.symm hp.1),if_neg (Ne.symm hp.2)]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
/-- Exact finite matching by swaps in a permitted subset. This is external
finite-list induction, not an object-internal permutation compiler. -/
theorem allocate_finite (X Y : List M.Num) (P : M.Num → Prop)
    (hX : X.Nodup) (hY : Y.Nodup) (hL : X.length = Y.length)
    (hx : ∀ x ∈ X, P x) (hy : ∀ y ∈ Y, P y) :
    ∃ L : List (Move M), (∀ p ∈ L, P p.1 ∧ P p.2) ∧
      X.map (image M L) = Y := by
  classical
  generalize hn : X.length = n
  induction n using Nat.strongRecOn generalizing X Y P with
  | ind n ih =>
   cases X with
   | nil =>
     have : Y = [] := List.length_eq_zero_iff.mp hL.symm
     subst Y
     exact ⟨[],by simp,by simp⟩
   | cons x X =>
    cases Y with
    | nil => simp at hL
    | cons y Y =>
      have hx0 := hx x (by simp)
      have hy0 := hy y (by simp)
      have hxy : swap M x y x = y := by simp [swap]
      have hx' := List.nodup_cons.mp hX
      have hy' := List.nodup_cons.mp hY
      have hm : (X.map (swap M x y)).Nodup := hx'.2.map (fun _ _ he => swap_inj M x y he)
      have hP : ∀ z ∈ X.map (swap M x y), P z ∧ z ≠ y := by
        intro z hz
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
        have hne : swap M x y a ≠ y := by
          intro he
          exact hx'.1 (swap_inj M x y (he.trans hxy.symm) ▸ ha)
        refine ⟨?_,hne⟩
        by_cases hax : a=x
        · simp [swap,hax,hy0]
        by_cases hay : a=y
        · have hyx : y ≠ x := by simpa [hay] using hax
          simp [swap,hay,hyx,hx0]
        simp [swap,hax,hay,hx a (by simp [ha])]
      have hQ : ∀ z ∈ Y, P z ∧ z ≠ y := by
        intro z hz
        exact ⟨hy z (by simp [hz]),fun he => hy'.1 (he ▸ hz)⟩
      have hlen : (X.map (swap M x y)).length < n := by simp only [List.length_cons] at hn; simp; omega
      obtain ⟨L,hLp,hmap⟩ := ih (X.map (swap M x y)).length hlen _ Y (fun z => P z ∧ z ≠ y) hm hy'.2
        (by simpa using hL) hP hQ rfl
      refine ⟨(x,y)::L,?_,?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact ⟨hx0,hy0⟩
        · exact ⟨(hLp p hp).1.1,(hLp p hp).2.1⟩
      · change image M L (swap M x y x) :: X.map (fun z => image M L (swap M x y z)) = y :: Y
        rw [hxy,image_fixed M L y (fun p hp => ⟨(hLp p hp).1.2,(hLp p hp).2.2⟩)]
        have hmap' : X.map (fun z => image M L (swap M x y z)) = Y := by simpa only [List.map_map,Function.comp_def] using hmap
        rw [hmap']
theorem query_refute (ell : ℕ) : ∃ N, ∀ (n m : M.Num) (J : Board M) (X Y : List M.Num),
    M.le (Small.num M N) m → M.le m n → J.valid n →
    M.le J.D.H (Descent.pow M m ell) →
    X.Nodup → Y.Nodup → X.length = Y.length →
    (∀ x ∈ X, M.lt x n) → (∀ y ∈ Y, M.lt y n ∧ ¬ M.lt y m) →
    ∃ G, Graph.simple M n G ∧
      ¬ (J.yes n G ↔ Graph.has M n G (max 2 ell+1)) ∧
      ∀ i, M.lt i n → ∀ j, M.lt j n → (i ∈ X ∨ j ∈ X) →
        ¬ M.bit G (coord M n i j) := by
  obtain ⟨N,hN⟩ := finite_prefix_refute M ell
  refine ⟨N,?_⟩
  intro n m J X Y hn hm hv hs hX hY hL hx hy
  obtain ⟨L,hl,he⟩ := allocate_finite M X Y (fun x => M.lt x n) hX hY hL hx
    (fun y hy' => (hy y hy').1)
  obtain ⟨G,hg,hr,hq⟩ := hN n m J L hn hm hv hs hl
  refine ⟨G,hg,hr,?_⟩
  have hp : ∀ x ∈ X, ¬ M.lt (image M L x) m := by
    intro x hx
    apply (hy _ _).2
    rw [← he]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  intro i hi j hj h
  exact hq i hi j hj (h.imp (hp i) (hp j))
#print axioms query_refute
#print axioms image_fixed
#print axioms allocate_finite
end R2705
