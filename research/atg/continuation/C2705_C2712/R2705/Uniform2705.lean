import Allocate2705
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
namespace R2705
open R2697 Link Simulation
theorem finite_prefix_uniform (ell : ℕ) : ∃ N, ∀ (M : VPVModel.{0}) (n m : M.Num) (J : Board M) (L : List (Move M)),
    M.le (Small.num M N) m → M.le m n → J.valid n →
    M.le J.D.H (Descent.pow M m ell) → legal M n L →
    ∃ G : M.Str, Graph.simple M n G ∧
      ¬ (J.yes n G ↔ Graph.has M n G (max 2 ell+1)) ∧
      ∀ i, M.lt i n → ∀ j, M.lt j n →
        (¬ M.lt (image M L i) m ∨ ¬ M.lt (image M L j) m) →
        ¬ M.bit G (coord M n i j) := by
  obtain ⟨N,hN⟩ := R2689.prefix_lower ell
  refine ⟨N,?_⟩
  intro M n m J L hn hm hv hs hl
  have hd := forward_D M n J L
  obtain ⟨G,_,hg,he⟩ := hN M n m (forward M n J L) hn hm (forward_valid M n J L hl hv) (by rwa [hd])
  refine ⟨back M n L (R2689.pad M m n G),back_simple M n L _ hl hg,?_,?_⟩
  · intro hh
    exact he ((back_support M n L J _ hl).trans (hh.trans (back_has M n L _ _ hl)))
  · intro i hi j hj hout hb
    exact R2689.pad_outside M m n G (image_range M n L i hl hi) (image_range M n L j hl hj) hout ((back_edge M n L _ i j hl hi hj).mp hb)
theorem query_refute_uniform (ell : ℕ) : ∃ N, ∀ (M : VPVModel.{0}) (n m : M.Num) (J : Board M) (X Y : List M.Num),
    M.le (Small.num M N) m → M.le m n → J.valid n →
    M.le J.D.H (Descent.pow M m ell) →
    X.Nodup → Y.Nodup → X.length = Y.length →
    (∀ x ∈ X, M.lt x n) → (∀ y ∈ Y, M.lt y n ∧ ¬ M.lt y m) →
    ∃ G, Graph.simple M n G ∧
      ¬ (J.yes n G ↔ Graph.has M n G (max 2 ell+1)) ∧
      ∀ i, M.lt i n → ∀ j, M.lt j n → (i ∈ X ∨ j ∈ X) →
        ¬ M.bit G (coord M n i j) := by
  obtain ⟨N,hN⟩ := finite_prefix_uniform ell
  refine ⟨N,?_⟩
  intro M n m J X Y hn hm hv hs hX hY hL hx hy
  obtain ⟨L,hl,he⟩ := allocate_finite M X Y (fun x => M.lt x n) hX hY hL hx
    (fun y hy' => (hy y hy').1)
  obtain ⟨G,hg,hr,hq⟩ := hN M n m J L hn hm hv hs hl
  refine ⟨G,hg,hr,?_⟩
  have hp : ∀ x ∈ X, ¬ M.lt (image M L x) m := by
    intro x hx
    apply (hy _ _).2
    rw [← he]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  intro i hi j hj h
  exact hq i hi j hj (h.imp (hp i) (hp j))
#print axioms finite_prefix_uniform
#print axioms query_refute_uniform
end R2705
