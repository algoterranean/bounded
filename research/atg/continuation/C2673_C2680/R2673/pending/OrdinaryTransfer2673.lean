import GraphTransfer2673
import FeasibleLowerBounds.OliveiraBinary

open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Word Word.Bootstrap Word.Bootstrap.Jerabek
open FeasibleLowerBounds.Internal.Oliveira
open FeasibleLowerBounds.TermTime (Std)
open FirstOrder FirstOrder.Language
namespace R2673
open Ordinary
noncomputable section

variable {n s : ℕ}
def ordinarySupport (C : FeasibleLowerBounds.Circuit n s) (cap : ℕ) (g : FeasibleLowerBounds.Graph) : Prop :=
  boardArith Std (Chrono.board C) n cap (Ordinary.table n n g)

theorem ordinary_support (C : FeasibleLowerBounds.Circuit n s) (cap : ℕ)
    (hc : cap ≠ 0) {g : FeasibleLowerBounds.Graph} (hg : Ordinary.Simple n g) :
    ordinarySupport C cap g ↔ C.value g := by
  obtain ⟨hs,he⟩ := Ordinary.encode hg
  unfold ordinarySupport
  have ho := Chrono.output C hs
  rw [he] at ho
  exact (board_support Std (Chrono.board C) n cap _ hc).symm.trans ho

/-- Obtain an ordinary explicit graph counterexample from the literal
first-order arithmetic support lower-bound sentence, not from an independent
external numeric lower bound. -/
theorem ordinary_counterexample {ℓ k N : ℕ} (h : Bound (sentence ℓ k N))
    (C : FeasibleLowerBounds.Circuit n s) (cap : ℕ)
    (hc : cap ≠ 0) (hn : N ≤ n) (hs : s ≤ n^ℓ) :
    ∃ g, Ordinary.Simple n g ∧ ¬(ordinarySupport C cap g ↔ FeasibleLowerBounds.Clique n k g) := by
  let η := Inputs.supply Std n (Chrono.board C)
  let v := Count.allOnes Std cap
  have hv : Std.len v = cap := Partial.length_ones Std (.var .here) (num1 Std cap)
  have hw : Inputs.width.eval Std.toLFPInterp η = n := Inputs.width_eq Std n (Chrono.board C)
  have hb0 : Inputs.desc.read Std η = Chrono.board C := Inputs.read_eq Std n (Chrono.board C)
  have hp : (premise ℓ N).Realize Std.toLFPInterp (ScopedEnv.cons v η) := by
    apply (premise_iff Std η v ℓ N).mpr
    erw [hw,hb0,hv]
    exact ⟨hc,by erw [FeasibleLowerBounds.TermTime.Bridge.literal]; exact hn,Chrono.valid C,
      by erw [FeasibleLowerBounds.TermTime.Bridge.power]; exact hs⟩
  obtain ⟨G,hG⟩ := Ordinary.meaning h (ScopedEnv.cons v η) hp
  have he := (mismatch_iff Std G η v k).mp hG
  erw [hw,hb0,hv] at he
  let g := Ordinary.adj n G
  have hg : Ordinary.Simple n g := Ordinary.simple he.1
  refine ⟨g,hg,fun hgood => he.2 ?_⟩
  have hb := ((board_support Std (Chrono.board C) n cap G hc).symm.trans (Chrono.output C he.1)).trans
    (ordinary_support C cap hc hg).symm
  exact hb.trans (hgood.trans (Ordinary.clique n G k).symm)

/-- Same N for the actual literal PV₁ derivation and ordinary binary
arithmetic-support circuit lower bound under the original graph encoding. -/
theorem arithmetic_clique (ℓ : ℕ) : ∃ N, Bound (sentence ℓ (max 2 ℓ+1) N) ∧
    ∀ n ≥ N, ∀ s, ∀ C : FeasibleLowerBounds.Circuit n s, ∀ cap ≠ 0,
      (∀ g, Ordinary.Simple n g → (ordinarySupport C cap g ↔ FeasibleLowerBounds.Clique n (max 2 ℓ+1) g)) →
      n^ℓ < s := by
  obtain ⟨N,h⟩ := arith_proof ℓ
  refine ⟨N,h,?_⟩
  intro n hn s C cap hc hgood
  by_contra! hs
  obtain ⟨g,hg,he⟩ := ordinary_counterexample h C cap hc hn hs
  exact he (hgood g hg)

#print axioms ordinary_support
#print axioms ordinary_counterexample
#print axioms arithmetic_clique

end
end R2673
