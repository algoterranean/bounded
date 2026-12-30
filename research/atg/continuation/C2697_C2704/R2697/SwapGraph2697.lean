import Swap2697
import PrefixBoard2689

open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
namespace R2697
open Link Simulation
variable {Γ : List Sort2}
variable (M : VPVModel.{0})

abbrev GArgs : List Sort2 := [.num,.num,.num,.str]
def graphSwapSpec : Sigma0BFormula (Matrix.Cell GArgs) :=
  let j := LFPNumTerm.var (Γ := Matrix.Cell GArgs) .here
  let i := LFPNumTerm.var (Γ := Matrix.Cell GArgs) (.there .here)
  let n := LFPNumTerm.var (Γ := Matrix.Cell GArgs) (.there (.there .here))
  let a := LFPNumTerm.var (Γ := Matrix.Cell GArgs) (.there (.there (.there .here)))
  let b := LFPNumTerm.var (Γ := Matrix.Cell GArgs) (.there (.there (.there (.there .here))))
  let G := LFPStrTerm.svar (Γ := Matrix.Cell GArgs) (.there (.there (.there (.there (.there .here)))))
  .bit G (.add (.mul (swapTerm a b i) n) (swapTerm a b j))

def graphData (n a b : M.Num) (G : M.Str) : Context M GArgs :=
  ScopedEnv.cons n (ScopedEnv.cons a (ScopedEnv.cons b (Count.on M G)))

def swapGraph (n a b : M.Num) (G : M.Str) :=
  Matrix.make M graphSwapSpec (graphData M n a b G) n n

def swapGraphTerm (n a b : LFPNumTerm Γ) (G : LFPStrTerm Γ) :=
  LFPStrTerm.compStr Matrix.cap (Matrix.code graphSwapSpec)
    (.consNum n (.consNum n (.consNum n (.consNum a (.consNum b (.consStr G .nil))))))

theorem swapGraphTerm_spec (n a b : LFPNumTerm Γ) (G : LFPStrTerm Γ) (ρ : Context M Γ) :
    (swapGraphTerm n a b G).eval M.toLFPInterp ρ =
      swapGraph M (n.eval M.toLFPInterp ρ) (a.eval M.toLFPInterp ρ) (b.eval M.toLFPInterp ρ)
       (G.eval M.toLFPInterp ρ) := rfl

theorem graph_bit (n a b : M.Num) (G : M.Str) {i j : M.Num}
    (hi : M.lt i n) (hj : M.lt j n) :
    M.bit (swapGraph M n a b G) (coord M n i j) ↔
      M.bit G (coord M n (swap M a b i) (swap M a b j)) := by
  rw [swapGraph,Matrix.at_cell _ _ _ _ _ hi hj]
  simp only [graphSwapSpec,Sigma0BFormula.Realize,LFPNumTerm.eval,swapTerm_spec]
  rfl

theorem simple_swap (n a b : M.Num) (G : M.Str)
    (ha : M.lt a n) (hb : M.lt b n) (hg : Graph.simple M n G) :
    Graph.simple M n (swapGraph M n a b G) := by
  refine ⟨Matrix.length _ _ _ _ _,?_,?_⟩
  · intro i hi h
    exact hg.2.1 _ (swap_lt M ha hb hi) ((graph_bit M n a b G hi hi).mp h)
  · intro i hi j hj
    rw [graph_bit M n a b G hi hj,graph_bit M n a b G hj hi]
    exact hg.2.2 _ (swap_lt M ha hb hi) _ (swap_lt M ha hb hj)

theorem swap_set_twice (n a b : M.Num) (S : M.Str)
    (ha : M.lt a n) (hb : M.lt b n) (hS : M.le (M.len S) n) :
    swapSet M n a b (swapSet M n a b S) = S := by
  apply M.str_ext
  intro i
  rw [set_bit]
  by_cases hi : M.lt i n
  · rw [and_iff_right hi,set_bit,and_iff_right (swap_lt M ha hb hi),swap_twice]
  · simp only [hi,false_and,false_iff]
    intro h
    exact hi (ltLe M (M.l1 _ _ h) hS)

theorem clique_swap (n a b : M.Num) (G S : M.Str) (ha : M.lt a n) (hb : M.lt b n) :
    clique M n (swapGraph M n a b G) (swapSet M n a b S) ↔ clique M n G S := by
  constructor
  · intro h i hi j hj hx hy hd
    have hi' := swap_lt M ha hb hi
    have hj' := swap_lt M ha hb hj
    have hx' : M.bit (swapSet M n a b S) (swap M a b i) :=
      (set_bit M n a b S _).mpr ⟨hi',by rw [swap_twice]; exact hx⟩
    have hy' : M.bit (swapSet M n a b S) (swap M a b j) :=
      (set_bit M n a b S _).mpr ⟨hj',by rw [swap_twice]; exact hy⟩
    have hd' := fun he => hd (swap_inj M a b he)
    have he := (graph_bit M n a b G hi' hj').mp (h _ hi' _ hj' hx' hy' hd')
    rwa [swap_twice,swap_twice] at he
  · intro h i hi j hj hx hy hd
    exact (graph_bit M n a b G hi hj).mpr
      (h _ (swap_lt M ha hb hi) _ (swap_lt M ha hb hj) ((set_bit M n a b S i).mp hx).2
        ((set_bit M n a b S j).mp hy).2 (fun he => hd (swap_inj M a b he)))

theorem has_swap (n a b : M.Num) (G : M.Str) (k : ℕ) (ha : M.lt a n) (hb : M.lt b n) :
    Graph.has M n (swapGraph M n a b G) k ↔ Graph.has M n G k := by
  constructor
  · rintro ⟨S,hS,hc,hh⟩
    refine ⟨swapSet M n a b S,swap_set_len M n a b S,(swap_count M n a b S ha hb).trans hc,?_⟩
    apply (clique_swap M n a b G (swapSet M n a b S) ha hb).mp
    rwa [swap_set_twice M n a b S ha hb hS]
  · rintro ⟨S,hS,hc,hh⟩
    exact ⟨swapSet M n a b S,swap_set_len M n a b S,(swap_count M n a b S ha hb).trans hc,
      (clique_swap M n a b G S ha hb).mpr hh⟩

/-- The actual source row transposition, leaving masks and all DAG wires
unchanged. Thus fixed paid transpositions are gate-preserving. -/
def sourceSwapRow : LFPStrTerm (.num :: GArgs) :=
  let i := LFPNumTerm.var (Γ := .num :: GArgs) .here
  let n := LFPNumTerm.var (Γ := .num :: GArgs) (.there .here)
  let a := LFPNumTerm.var (Γ := .num :: GArgs) (.there (.there .here))
  let b := LFPNumTerm.var (Γ := .num :: GArgs) (.there (.there (.there .here)))
  let S := LFPStrTerm.svar (Γ := .num :: GArgs) (.there (.there (.there (.there .here))))
  swapSetTerm n a b (rowTerm S n i)

def swapSource (n a b H : M.Num) (X : Source.ListIn M) : Source.ListIn M :=
  ⟨X.mask,Tabulate.table sourceSwapRow M (graphData M n a b X.entries) n H⟩

theorem swapSource_row (n a b H : M.Num) (X : Source.ListIn M) {i : M.Num}
    (hi : M.lt i H) :
    row M (swapSource M n a b H X).entries n i =
      swapSet M n a b (row M X.entries n i) := by
  unfold swapSource
  rw [Tabulate.atRow sourceSwapRow M _ _ _ hi (by
    simp only [sourceSwapRow,swapSetTerm_spec,rowTerm_spec,LFPNumTerm.eval,LFPStrTerm.eval]
    exact swap_set_len M _ _ _ _)]
  rw [sourceSwapRow,swapSetTerm_spec,rowTerm_spec]
  rfl

theorem swapSource_valid (n a b H : M.Num) (X : Source.ListIn M) {i : M.Num}
    (ha : M.lt a n) (hb : M.lt b n) (hi : M.lt i H) (hv : Source.valid M n X i) :
    Source.valid M n (swapSource M n a b H X) i := by
  intro h
  unfold Source.vertices Source.legal
  rw [swapSource_row M n a b H X hi,swap_count M n a b _ ha hb]
  exact hv h

theorem swapSource_bits (n a b H : M.Num) (X : Source.ListIn M) (G : M.Str)
    (ha : M.lt a n) (hb : M.lt b n) :
    Source.bits M n (swapSource M n a b H X) (swapGraph M n a b G) H =
      Source.bits M n X G H := by
  apply M.str_ext
  intro i
  by_cases hi : M.lt i H
  · have he : Signal.on M (row M (Source.bits M n (swapSource M n a b H X)
      (swapGraph M n a b G) H) M.one i) ↔
        Signal.on M (row M (Source.bits M n X G H) M.one i) := by
      rw [Source.bits_at M _ _ _ _ _ hi,Source.bits_at M _ _ _ _ _ hi]
      unfold Source.vertices
      rw [swapSource_row M n a b H X hi,clique_swap M n a b G _ ha hb]
      rfl
    rwa [R2689.signal_row,R2689.signal_row] at he
  · constructor
    · intro h
      exact (hi (ltLe M (M.l1 _ _ h) (R2689.bits_bound M n H _ _))).elim
    · intro h
      exact (hi (ltLe M (M.l1 _ _ h) (R2689.bits_bound M n H _ _))).elim

def swapBoard (n a b : M.Num) (J : Board M) : Board M :=
  ⟨J.D,swapSource M n a b (M.add J.D.H M.one) J.left,swapSource M n a b J.D.H J.right⟩

theorem swapBoard_valid (n a b : M.Num) (J : Board M)
    (ha : M.lt a n) (hb : M.lt b n) (hv : J.valid n) :
    (swapBoard M n a b J).valid n := by
  exact ⟨fun i hi => swapSource_valid M n a b _ _ ha hb ((M.b11 _ _).mp hi) (hv.1 i hi),
    fun i hi => swapSource_valid M n a b _ _ ha hb hi (hv.2 i hi)⟩

theorem swapBoard_support (n a b : M.Num) (J : Board M) (G : M.Str)
    (ha : M.lt a n) (hb : M.lt b n) :
    (swapBoard M n a b J).yes n (swapGraph M n a b G) ↔ J.yes n G := by
  unfold swapBoard Board.yes
  rw [swapSource_bits M n a b _ _ G ha hb,swapSource_bits M n a b _ _ G ha hb]

#print axioms swapGraphTerm_spec
#print axioms graph_bit
#print axioms simple_swap
#print axioms swap_set_twice
#print axioms clique_swap
#print axioms has_swap
#print axioms swapSource_row
#print axioms swapSource_valid
#print axioms swapSource_bits
#print axioms swapBoard_valid
#print axioms swapBoard_support
end R2697
