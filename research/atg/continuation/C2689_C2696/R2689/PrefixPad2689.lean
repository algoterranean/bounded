import FeasibleLowerBounds.OliveiraSentence
import FeasibleLowerBounds.Graph
import FeasibleLowerBounds.SimpleTest

/-! Prefix induced embedding of a graph into a larger vertex domain,
with all remaining vertices isolated. Actual LPV term and preservation
of clique witnesses in arbitrary nonstandard model lengths. -/
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Word Word.Bootstrap Word.Bootstrap.Jerabek
open FeasibleLowerBounds.Internal.Oliveira
open FirstOrder FirstOrder.Language
namespace R2689
open Link Simulation
variable {Γ : List Sort2}
variable (M : VPVModel.{0})

abbrev PadArgs : List Sort2 := [.num,.str]
def padSpec : Sigma0BFormula (Matrix.Cell PadArgs) :=
  let i := LFPNumTerm.var (Γ := Matrix.Cell PadArgs) (.there .here)
  let j := LFPNumTerm.var (Γ := Matrix.Cell PadArgs) .here
  let m := LFPNumTerm.var (Γ := Matrix.Cell PadArgs) (.there (.there .here))
  let G := LFPStrTerm.svar (Γ := Matrix.Cell PadArgs) (.there (.there (.there .here)))
  .and (.and (.leNum i m) (.not (.eqNum i m)))
    (.and (.and (.leNum j m) (.not (.eqNum j m))) (.bit G (.add (.mul i m) j)))

def padTerm (m n : LFPNumTerm Γ) (G : LFPStrTerm Γ) :=
  LFPStrTerm.compStr Matrix.cap (Matrix.code padSpec)
    (.consNum n (.consNum n (.consNum m (.consStr G .nil))))

def pad (m n : M.Num) (G : M.Str) :=
  Matrix.make M padSpec (ScopedEnv.cons m (Count.on M G)) n n

theorem padTerm_spec (m n : LFPNumTerm Γ) (G : LFPStrTerm Γ) (ρ : Context M Γ) :
    (padTerm m n G).eval M.toLFPInterp ρ =
      pad M (m.eval M.toLFPInterp ρ) (n.eval M.toLFPInterp ρ) (G.eval M.toLFPInterp ρ) := rfl

theorem pad_edge (m n : M.Num) (G : M.Str) {i j : M.Num}
    (hi : M.lt i n) (hj : M.lt j n) :
    M.bit (pad M m n G) (coord M n i j) ↔
      M.lt i m ∧ M.lt j m ∧ M.bit G (coord M m i j) :=
  Matrix.at_cell M padSpec _ _ _ hi hj

theorem pad_outside (m n : M.Num) (G : M.Str) {i j : M.Num}
    (hi : M.lt i n) (hj : M.lt j n)
    (hout : ¬ M.lt i m ∨ ¬ M.lt j m) :
    ¬ M.bit (pad M m n G) (coord M n i j) := by
  intro he
  obtain ⟨a,b,_⟩ := (pad_edge M m n G hi hj).mp he
  exact hout.elim (fun h => h a) (fun h => h b)

theorem simple_pad (m n : M.Num) (G : M.Str) (hg : Graph.simple M m G) :
    Graph.simple M n (pad M m n G) := by
  refine ⟨Matrix.length _ _ _ _ _,?_,?_⟩
  · intro i hi h
    obtain ⟨hm,_,he⟩ := (pad_edge M m n G hi hi).mp h
    exact hg.2.1 i hm he
  · intro i hi j hj
    rw [pad_edge M m n G hi hj,pad_edge M m n G hj hi]
    constructor
    · rintro ⟨a,b,e⟩
      exact ⟨b,a,(hg.2.2 i a j b).mp e⟩
    · rintro ⟨a,b,e⟩
      exact ⟨b,a,(hg.2.2 j a i b).mp e⟩

/-- No vertices past the shorter word length contribute to its count,
including at internal nonstandard bounds. -/
theorem count_prefix (m n : M.Num) (S : M.Str) (hm : M.le m n)
    (hS : M.le (M.len S) m) : Count.total M S n = Count.total M S m := by
  have hle := Count.prefix_le M S hm
  by_contra hn
  obtain ⟨i,hi,hb,he⟩ := Count.index_surj M (X := S) (n := n)
    (k := Count.total M S m) ⟨hle,Ne.symm hn⟩
  have him := ltLe M (M.l1 _ _ hb) hS
  exact (Count.index_lt M him hb).2 he

/-- A clique support not of size one cannot include an isolated suffix
vertex. Works also for the empty source term. -/
theorem clique_inside (m n : M.Num) (G S : M.Str)
    (hc : Count.total M S n ≠ M.one)
    (h : clique M n (pad M m n G) S) :
    ∀ i, M.lt i n → M.bit S i → M.lt i m := by
  intro i hi hb
  by_contra hn
  apply hc
  refine M.b7 _ _ (Count.singleton M S n ?_) (one_le M (Count.positive_of_hit M hi hb))
  have he (j : M.Num) (hj : M.lt j n) (hy : M.bit S j) : i = j := by
    by_contra hd
    exact hn ((pad_edge M m n G hi hj).mp (h i hi j hj hb hy hd)).1
  exact fun a ha h₁ b hb h₂ => (he a ha h₁).symm.trans (he b hb h₂)

/-- Exact same vertex-set witness is transported, not merely truth. -/
theorem clique_pad_iff (m n : M.Num) (G S : M.Str) (hm : M.le m n)
    (hs : M.le (M.len S) m) :
    clique M n (pad M m n G) S ↔ clique M m G S := by
  constructor
  · intro h i hi j hj hx hy hd
    exact ((pad_edge M m n G (ltLe M hi hm) (ltLe M hj hm)).mp
      (h i (ltLe M hi hm) j (ltLe M hj hm) hx hy hd)).2.2
  · intro h i hi j hj hx hy hd
    have him := ltLe M (M.l1 _ _ hx) hs
    have hjm := ltLe M (M.l1 _ _ hy) hs
    exact (pad_edge M m n G hi hj).mpr ⟨him,hjm,h i him j hjm hx hy hd⟩

theorem has_pad (m n : M.Num) (G : M.Str) (k : ℕ) (hk : 2 ≤ k) (hm : M.le m n) :
    Graph.has M n (pad M m n G) k ↔ Graph.has M m G k := by
  constructor
  · rintro ⟨S,hSn,hcnt,hc⟩
    have hn : Count.total M S n ≠ M.one := by
      intro he
      have he' : M.le (Small.num M k) (Small.num M 1) := by
        rw [←hcnt,he,Small.one]
        exact reflN _ _
      have := (Small.le_iff M).mp he'
      omega
    have hSm : M.le (M.len S) m := leFromBits M (fun i hi =>
      clique_inside M m n G S hn hc i (ltLe M (M.l1 _ _ hi) hSn) hi)
    exact ⟨S,hSm,(count_prefix M m n S hm hSm).symm.trans hcnt,
      (clique_pad_iff M m n G S hm hSm).mp hc⟩
  · rintro ⟨S,hSm,hcnt,hc⟩
    exact ⟨S,M.le_trans hSm hm,(count_prefix M m n S hm hSm).trans hcnt,
      (clique_pad_iff M m n G S hm hSm).mpr hc⟩

/-- The represented graph witness set itself is unchanged. Thus absence
of represented clique witnesses is preserved by this particular padding. -/
theorem witness_pad (m n : M.Num) (G S : M.Str) (k : ℕ) (hk : 2 ≤ k) (hm : M.le m n) :
    (M.le (M.len S) n ∧ Count.total M S n = Small.num M k ∧ clique M n (pad M m n G) S) ↔
    (M.le (M.len S) m ∧ Count.total M S m = Small.num M k ∧ clique M m G S) := by
  constructor
  · rintro ⟨hSn,hcnt,hc⟩
    have hn : Count.total M S n ≠ M.one := by
      intro he
      have he' : M.le (Small.num M k) (Small.num M 1) := by
        rw [←hcnt,he,Small.one]
        exact reflN _ _
      have := (Small.le_iff M).mp he'
      omega
    have hSm : M.le (M.len S) m := leFromBits M (fun i hi =>
      clique_inside M m n G S hn hc i (ltLe M (M.l1 _ _ hi) hSn) hi)
    exact ⟨hSm,(count_prefix M m n S hm hSm).symm.trans hcnt,
      (clique_pad_iff M m n G S hm hSm).mp hc⟩
  · rintro ⟨hSm,hcnt,hc⟩
    exact ⟨M.le_trans hSm hm,(count_prefix M m n S hm hSm).trans hcnt,
      (clique_pad_iff M m n G S hm hSm).mpr hc⟩

#print axioms padTerm_spec
#print axioms pad_edge
#print axioms pad_outside
#print axioms simple_pad
#print axioms count_prefix
#print axioms clique_inside
#print axioms clique_pad_iff
#print axioms has_pad
#print axioms witness_pad
end R2689
