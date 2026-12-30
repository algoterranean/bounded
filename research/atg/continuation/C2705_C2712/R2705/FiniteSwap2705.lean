import SwapGraph2697
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
namespace R2705
open R2697 Link Simulation
variable (M : VPVModel.{0})
abbrev Move (M : VPVModel.{0}) := M.Num × M.Num
def forward (n : M.Num) (J : Board M) (L : List (Move M)) : Board M :=
  L.foldl (fun J p => swapBoard M n p.1 p.2 J) J
def back (n : M.Num) (L : List (Move M)) (G : M.Str) : M.Str :=
  L.foldr (fun p G => swapGraph M n p.1 p.2 G) G
noncomputable def image (L : List (Move M)) (x : M.Num) : M.Num :=
  L.foldl (fun x p => swap M p.1 p.2 x) x
def legal (n : M.Num) (L : List (Move M)) :=
  ∀ p ∈ L, M.lt p.1 n ∧ M.lt p.2 n
theorem image_range (n : M.Num) (L : List (Move M)) (x : M.Num) (h : legal M n L) (hx : M.lt x n) :
    M.lt (image M L x) n := by
  induction L generalizing x with
  | nil => exact hx
  | cons p L ih =>
    exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq)) (swap_lt M (h p (by simp)).1 (h p (by simp)).2 hx)
theorem forward_valid (n : M.Num) (J : Board M) (L : List (Move M)) (h : legal M n L) (hv : J.valid n) :
    (forward M n J L).valid n := by
  induction L generalizing J with
  | nil => exact hv
  | cons p L ih =>
    exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq)) (swapBoard_valid M n _ _ J (h p (by simp)).1 (h p (by simp)).2 hv)
theorem back_simple (n : M.Num) (L : List (Move M)) (G : M.Str) (h : legal M n L) (hv : Graph.simple M n G) :
    Graph.simple M n (back M n L G) := by
  induction L with
  | nil => exact hv
  | cons p L ih =>
    exact simple_swap M n _ _ _ (h p (by simp)).1 (h p (by simp)).2 (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
theorem back_has (n : M.Num) (L : List (Move M)) (G : M.Str) (k : ℕ) (h : legal M n L) :
    Graph.has M n (back M n L G) k ↔ Graph.has M n G k := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    exact (has_swap M n _ _ _ k (h p (by simp)).1 (h p (by simp)).2).trans (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
theorem back_edge (n : M.Num) (L : List (Move M)) (G : M.Str) (i j : M.Num) (h : legal M n L) (hi : M.lt i n) (hj : M.lt j n) :
    M.bit (back M n L G) (coord M n i j) ↔ M.bit G (coord M n (image M L i) (image M L j)) := by
  induction L generalizing i j with
  | nil => rfl
  | cons p L ih =>
    exact (graph_bit M n _ _ _ hi hj).trans (ih _ _ (fun q hq => h q (List.mem_cons_of_mem _ hq)) (swap_lt M (h p (by simp)).1 (h p (by simp)).2 hi) (swap_lt M (h p (by simp)).1 (h p (by simp)).2 hj))
theorem clique_congr (n : M.Num) (G K S : M.Str)
    (h : ∀ i, M.lt i n → ∀ j, M.lt j n → (M.bit G (coord M n i j) ↔ M.bit K (coord M n i j))) :
    clique M n G S ↔ clique M n K S := by
  constructor <;> intro hh i hi j hj hx hy hd
  · exact (h i hi j hj).mp (hh i hi j hj hx hy hd)
  · exact (h i hi j hj).mpr (hh i hi j hj hx hy hd)
theorem source_congr (n H : M.Num) (X : Source.ListIn M) (G K : M.Str)
    (h : ∀ i, M.lt i n → ∀ j, M.lt j n → (M.bit G (coord M n i j) ↔ M.bit K (coord M n i j))) :
    Source.bits M n X G H = Source.bits M n X K H := by
  apply M.str_ext
  intro i
  by_cases hi : M.lt i H
  · have he : Signal.on M (row M (Source.bits M n X G H) M.one i) ↔
        Signal.on M (row M (Source.bits M n X K H) M.one i) := by
      rw [Source.bits_at M _ _ _ _ _ hi,Source.bits_at M _ _ _ _ _ hi]
      unfold Source.vertices
      rw [clique_congr M n G K _ h]
    rwa [R2689.signal_row,R2689.signal_row] at he
  · constructor <;> intro hb
    · exact (hi (ltLe M (M.l1 _ _ hb) (R2689.bits_bound M n H X G))).elim
    · exact (hi (ltLe M (M.l1 _ _ hb) (R2689.bits_bound M n H X K))).elim
theorem board_congr (n : M.Num) (J : Board M) (G K : M.Str)
    (h : ∀ i, M.lt i n → ∀ j, M.lt j n → (M.bit G (coord M n i j) ↔ M.bit K (coord M n i j))) :
    J.yes n G ↔ J.yes n K := by
  unfold Board.yes
  rw [source_congr M n _ _ G K h,source_congr M n _ _ G K h]
theorem reverse_support (n a b : M.Num) (J : Board M) (G : M.Str)
    (ha : M.lt a n) (hb : M.lt b n) :
    (swapBoard M n a b J).yes n G ↔ J.yes n (swapGraph M n a b G) := by
  have he : ∀ i, M.lt i n → ∀ j, M.lt j n → (M.bit G (coord M n i j) ↔
      M.bit (swapGraph M n a b (swapGraph M n a b G)) (coord M n i j)) := by
    intro i hi j hj
    rw [graph_bit M n a b _ hi hj,graph_bit M n a b _ (swap_lt M ha hb hi) (swap_lt M ha hb hj),swap_twice,swap_twice]
  exact (board_congr M n _ _ _ he).trans (swapBoard_support M n a b J _ ha hb)
theorem back_support (n : M.Num) (L : List (Move M)) (J : Board M) (G : M.Str)
    (h : legal M n L) : (forward M n J L).yes n G ↔ J.yes n (back M n L G) := by
  induction L generalizing J with
  | nil => rfl
  | cons p L ih =>
    exact (ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))).trans
      (reverse_support M n p.1 p.2 J _ (h p (by simp)).1 (h p (by simp)).2)
theorem forward_D (n : M.Num) (J : Board M) (L : List (Move M)) :
    (forward M n J L).D = J.D := by
  induction L generalizing J with
  | nil => rfl
  | cons p L ih => exact ih _
/-- Actual all-model hard graph after an arbitrary externally finite sequence
of paid swaps. Each listed query whose image touches suffix is false. -/
theorem finite_prefix_refute (ell : ℕ) : ∃ N, ∀ (n m : M.Num) (J : Board M) (L : List (Move M)),
    M.le (Small.num M N) m → M.le m n → J.valid n →
    M.le J.D.H (Descent.pow M m ell) → legal M n L →
    ∃ G : M.Str, Graph.simple M n G ∧
      ¬ (J.yes n G ↔ Graph.has M n G (max 2 ell+1)) ∧
      ∀ i, M.lt i n → ∀ j, M.lt j n →
        (¬ M.lt (image M L i) m ∨ ¬ M.lt (image M L j) m) →
        ¬ M.bit G (coord M n i j) := by
  obtain ⟨N,hN⟩ := R2689.prefix_lower ell
  refine ⟨N,?_⟩
  intro n m J L hn hm hv hs hl
  have hd := forward_D M n J L
  obtain ⟨G,_,hg,he⟩ := hN M n m (forward M n J L) hn hm (forward_valid M n J L hl hv) (by rwa [hd])
  refine ⟨back M n L (R2689.pad M m n G),back_simple M n L _ hl hg,?_,?_⟩
  · intro hh
    exact he ((back_support M n L J _ hl).trans (hh.trans (back_has M n L _ _ hl)))
  · intro i hi j hj hout hb
    exact R2689.pad_outside M m n G (image_range M n L i hl hi) (image_range M n L j hl hj) hout ((back_edge M n L _ i j hl hi hj).mp hb)
#print axioms forward_D
#print axioms clique_congr
#print axioms source_congr
#print axioms board_congr
#print axioms reverse_support
#print axioms back_support
#print axioms finite_prefix_refute
#print axioms image_range
#print axioms forward_valid
#print axioms back_simple
#print axioms back_has
#print axioms back_edge
end R2705
