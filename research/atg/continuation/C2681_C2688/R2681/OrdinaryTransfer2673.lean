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

/-- Exact all-model graph refuter property, including internal nonstandard
DAGs, with a single fixed exterior threshold. -/
def BoardRefutes (ℓ N : ℕ) : Prop :=
  ∀ (B : VPVModel.{0}) (n cap : B.Num) (K : Board B),
    cap ≠ B.zero → B.le (Small.num B N) n → K.valid n → B.le K.D.H (Descent.pow B n ℓ) →
    ∃ E : B.Str, Graph.simple B n E ∧ ¬ (boardArith B K n cap E ↔ Graph.has B n E (max 2 ℓ+1))

/-- Reuse the checked all-model-to-literal premise and mismatch equivalences
at the exact given threshold rather than choose a second threshold. -/
theorem derives_at (ℓ N : ℕ) (h : BoardRefutes ℓ N) :
    Bound (sentence ℓ (max 2 ℓ+1) N) := by
  apply finish
  apply derive _ _ (by simp [TenArgs,Inputs.Args])
  intro B ρ hp
  let cap : B.Str := ρ .here
  let ξ : Context B Inputs.Args := ⟨fun i => ρ (.there i)⟩
  have hr : ρ = (ScopedEnv.cons (D := SortCarrier B.Num B.Str) (i := .str) cap ξ : Context B TenArgs) := by
    ext s i
    cases i <;> rfl
  rw [hr] at hp ⊢
  obtain ⟨hc,hn,hv,hs⟩ := (premise_iff B ξ cap ℓ N).mp hp
  obtain ⟨G,hG⟩ := h B _ _ _ hc hn hv hs
  exact ⟨G,(mismatch_iff B G ξ cap _).mpr hG⟩

/-- Ordinary counterexample at the exact same threshold was provided by the
literal bound's all-model premise, now instantiated at the original Std
interpreter and original Chrono board packing. -/
theorem ordinary_counterexample {ℓ N : ℕ} (h : BoardRefutes ℓ N)
    (C : FeasibleLowerBounds.Circuit n s) (cap : ℕ)
    (hc : cap ≠ 0) (hn : N ≤ n) (hs : s ≤ n^ℓ) :
    ∃ g, Ordinary.Simple n g ∧ ¬(ordinarySupport C cap g ↔ FeasibleLowerBounds.Clique n (max 2 ℓ+1) g) := by
  have he := h Std n cap (Chrono.board C) hc
    (by erw [FeasibleLowerBounds.TermTime.Bridge.literal]; exact hn)
    (Chrono.valid C) (by erw [FeasibleLowerBounds.TermTime.Bridge.power]; exact hs)
  obtain ⟨G,hg,he⟩ := he
  let g := Ordinary.adj n G
  have hg' : Ordinary.Simple n g := Ordinary.simple hg
  refine ⟨g,hg',fun hgood => he ?_⟩
  have hb := ((board_support Std (Chrono.board C) n cap G hc).symm.trans (Chrono.output C hg)).trans
    (ordinary_support C cap hc hg').symm
  exact hb.trans (hgood.trans (Ordinary.clique n G (max 2 ℓ+1)).symm)

/-- Same N for the literal PV₁ proof and the ordinary binary
arithmetic-support circuit lower bound under original graph encoding. -/
theorem arithmetic_clique (ℓ : ℕ) : ∃ N, Bound (sentence ℓ (max 2 ℓ+1) N) ∧
    ∀ n ≥ N, ∀ s, ∀ C : FeasibleLowerBounds.Circuit n s, ∀ cap ≠ 0,
      (∀ g, Ordinary.Simple n g → (ordinarySupport C cap g ↔ FeasibleLowerBounds.Clique n (max 2 ℓ+1) g)) →
      n^ℓ < s := by
  obtain ⟨N,h⟩ := board_lower ℓ
  let h' : BoardRefutes ℓ N := h
  refine ⟨N,derives_at ℓ N h',?_⟩
  intro n hn s C cap hc hgood
  by_contra! hs
  obtain ⟨g,hg,he⟩ := ordinary_counterexample h' C cap hc hn hs
  exact he (hgood g hg)

#print axioms ordinary_support
#print axioms derives_at
#print axioms ordinary_counterexample
#print axioms arithmetic_clique

end
end R2673
