import PrefixPad2689

open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
namespace R2689
open Link Simulation
variable {Γ : List Sort2}
variable (M : VPVModel.{0})

/-- Preserve the original sources entirely inside the untouched prefix,
disable edge sources meeting isolated suffix, retain empty true terms. -/
abbrev SrcArgs : List Sort2 := [.num,.num,.str,.str]
abbrev SrcStage := .num :: SrcArgs

def keepSpec : OpenFormula SrcStage :=
  let i := LFPNumTerm.var (Γ := SrcStage) .here
  let n := LFPNumTerm.var (Γ := SrcStage) (.there .here)
  let m := LFPNumTerm.var (Γ := SrcStage) (.there (.there .here))
  let F := LFPStrTerm.svar (Γ := SrcStage) (.there (.there (.there .here)))
  let T := LFPStrTerm.svar (Γ := SrcStage) (.there (.there (.there (.there .here))))
  let sh : Sub SrcStage (.num :: SrcStage) := Sub.lift (fun r => .there r)
  let j := LFPNumTerm.var (Γ := .num :: SrcStage) .here
  let P := sh.strT (rowTerm T n i)
  let v := sh.natT m
  .and (.bit F i) (Graph.allBelow n
    (.imp (.bit P j) (.and (.leNum j v) (.not (.eqNum j v)))))

def restrictSpec : Sigma0BFormula (Matrix.Cell SrcArgs) :=
  let j := LFPNumTerm.var (Γ := Matrix.Cell SrcArgs) .here
  let i := LFPNumTerm.var (Γ := Matrix.Cell SrcArgs) (.there .here)
  let n := LFPNumTerm.var (Γ := Matrix.Cell SrcArgs) (.there (.there .here))
  let X := LFPStrTerm.svar (Γ := Matrix.Cell SrcArgs) (.there (.there (.there (.there (.there .here)))))
  .bit X (.add (.mul i n) j)

def srcData (n m : M.Num) (X : Source.ListIn M) : Context M SrcArgs :=
  ScopedEnv.cons n (ScopedEnv.cons m (ScopedEnv.cons X.mask (Count.on M X.entries)))

def restrictSource (n m H : M.Num) (X : Source.ListIn M) : Source.ListIn M :=
  ⟨Mark.flags M keepSpec (srcData M n m X) H,
    Matrix.make M restrictSpec (srcData M n m X) m H⟩

theorem keep_iff (n m H : M.Num) (X : Source.ListIn M) (i : M.Num) :
    M.bit (restrictSource M n m H X).mask i ↔
      M.lt i H ∧ M.bit X.mask i ∧ ∀ j, M.lt j n → M.bit (row M X.entries n i) j → M.lt j m := by
  rw [restrictSource,Mark.bit]
  apply and_congr Iff.rfl
  change keepSpec.Realize M.toLFPInterp (ScopedEnv.cons i (srcData M n m X)) ↔ _
  simp only [keepSpec,OpenFormula.Realize,Graph.allBelow_iff]
  apply and_congr Iff.rfl
  let ρ : Context M SrcStage := ScopedEnv.cons i (srcData M n m X)
  have h (j : M.Num) : (Sub.lift (fun r => .there r) : Sub SrcStage (.num :: SrcStage)).Matches
      M.toLFPInterp (ScopedEnv.cons j ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  apply forall_congr'
  intro j
  rfl

theorem restrict_cell (n m H : M.Num) (X : Source.ListIn M) {i j : M.Num}
    (hi : M.lt i H) (hj : M.lt j m) :
    M.bit (row M (restrictSource M n m H X).entries m i) j ↔ M.bit X.entries (coord M n i j) := by
  rw [entry,and_iff_right hj,restrictSource,Matrix.at_cell _ _ _ _ _ hi hj]
  rfl

theorem source_row_eq (n m H : M.Num) (X : Source.ListIn M) {i : M.Num}
    (hm : M.le m n) (hi : M.lt i H)
    (hin : ∀ j, M.lt j n → M.bit (row M X.entries n i) j → M.lt j m) :
    row M (restrictSource M n m H X).entries m i = row M X.entries n i := by
  apply M.str_ext
  intro j
  by_cases hj : M.lt j m
  · rw [restrict_cell M n m H X hi hj,entry,and_iff_right (ltLe M hj hm)]
  · have hn' : ¬ M.bit (row M X.entries n i) j := fun h => hj (hin j ((entry M _ _ _ _).mp h).1 h)
    rw [entry]
    simp [hj,hn']

theorem row_short_prefix (n m : M.Num) (S : M.Str) (hS : M.le (M.len S) n)
    (hin : ∀ j, M.lt j n → M.bit S j → M.lt j m) :
    M.le (M.len S) m := leFromBits M (fun j hj => hin j (ltLe M (M.l1 _ _ hj) hS) hj)

theorem restrict_valid (n m H : M.Num) (X : Source.ListIn M) {i : M.Num}
    (hm : M.le m n) (hv : Source.valid M n X i) :
    Source.valid M m (restrictSource M n m H X) i := by
  intro he
  obtain ⟨hi,hmask,hin⟩ := (keep_iff M n m H X i).mp he
  have heq := source_row_eq M n m H X hm hi hin
  have hlen := row_short_prefix M n m (row M X.entries n i) (Compact.row_short _ _ _ _) hin
  have hc := count_prefix M m n (row M X.entries n i) hm hlen
  unfold Source.legal Source.vertices
  rw [heq,←hc]
  exact hv hmask

theorem restrict_source_bit (n m H : M.Num) (X : Source.ListIn M) (G : M.Str) {i : M.Num}
    (hm : M.le m n) (hi : M.lt i H) (hv : Source.valid M n X i) :
    Signal.on M (row M (Source.bits M n X (pad M m n G) H) M.one i) ↔
      Signal.on M (row M (Source.bits M m (restrictSource M n m H X) G H) M.one i) := by
  rw [Source.bits_at M n X _ H i hi,Source.bits_at M m (restrictSource M n m H X) G H i hi]
  constructor
  · rintro ⟨hmask,hcl⟩
    have hc := Source.not_singleton M n (hv hmask)
    have hin := clique_inside M m n G (row M X.entries n i) hc hcl
    have heq := source_row_eq M n m H X hm hi hin
    have hlen := row_short_prefix M n m (row M X.entries n i) (Compact.row_short _ _ _ _) hin
    refine ⟨(keep_iff M n m H X i).mpr ⟨hi,hmask,hin⟩,?_⟩
    unfold Source.vertices
    rw [heq]
    exact (clique_pad_iff M m n G (row M X.entries n i) hm hlen).mp hcl
  · rintro ⟨hmask,hcl⟩
    obtain ⟨_,hmask',hin⟩ := (keep_iff M n m H X i).mp hmask
    have heq := source_row_eq M n m H X hm hi hin
    have hlen := row_short_prefix M n m (row M X.entries n i) (Compact.row_short _ _ _ _) hin
    refine ⟨hmask',?_⟩
    unfold Source.vertices at hcl
    rw [heq] at hcl
    exact (clique_pad_iff M m n G (row M X.entries n i) hm hlen).mpr hcl

theorem signal_row (S : M.Str) (i : M.Num) : Signal.on M (row M S M.one i) ↔ M.bit S i := by
  rw [Signal.on,entry,coord,mulOne M,M.b3,and_iff_right (Signal.zero_lt M)]

theorem bits_bound (n H : M.Num) (X : Source.ListIn M) (G : M.Str) :
    M.le (M.len (Source.bits M n X G H)) H := by
  unfold Source.bits Tabulate.table
  have h := Matrix.length M (Tabulate.test Source.truth) (Source.data M n M.zero X G) M.one H
  rwa [mulOne] at h

theorem restrict_source_bits (n m H : M.Num) (X : Source.ListIn M) (G : M.Str)
    (hm : M.le m n) (hv : ∀ i, M.lt i H → Source.valid M n X i) :
    Source.bits M n X (pad M m n G) H =
      Source.bits M m (restrictSource M n m H X) G H := by
  apply M.str_ext
  intro i
  by_cases hi : M.lt i H
  · have he := restrict_source_bit M n m H X G hm hi (hv i hi)
    rwa [signal_row,signal_row] at he
  · constructor
    · intro hb
      exact (hi (ltLe M (M.l1 _ _ hb) (bits_bound M n H X _))).elim
    · intro hb
      exact (hi (ltLe M (M.l1 _ _ hb) (bits_bound M m H _ G))).elim

def restrictBoard (n m : M.Num) (J : Board M) : Board M :=
  ⟨J.D,restrictSource M n m (M.add J.D.H M.one) J.left,restrictSource M n m J.D.H J.right⟩

theorem restrictBoard_valid (n m : M.Num) (J : Board M)
    (hm : M.le m n) (hv : J.valid n) :
    (restrictBoard M n m J).valid m := by
  exact ⟨fun i hi => restrict_valid M n m _ _ hm (hv.1 i hi),
    fun i hi => restrict_valid M n m _ _ hm (hv.2 i hi)⟩

theorem restrictBoard_support (n m : M.Num) (J : Board M) (G : M.Str)
    (hm : M.le m n) (hv : J.valid n) :
    J.yes n (pad M m n G) ↔ (restrictBoard M n m J).yes m G := by
  have hL := restrict_source_bits M n m (M.add J.D.H M.one) J.left G hm
      (fun i hi => hv.1 i ((M.b11 _ _).mpr hi))
  have hR := restrict_source_bits M n m J.D.H J.right G hm hv.2
  unfold Board.yes restrictBoard
  rw [hL,hR]

/-- The hard test graph can be confined to an untouched prefix of internal
size m. Every tested edge involving the remaining suffix is forced false.
Gate count is unchanged by restriction. -/
theorem prefix_lower (ℓ : ℕ) : ∃ N, ∀ (B : VPVModel.{0}) (n m : B.Num) (J : Board B),
    B.le (Small.num B N) m → B.le m n → J.valid n →
    B.le J.D.H (Descent.pow B m ℓ) → ∃ G : B.Str, Graph.simple B m G ∧
      Graph.simple B n (pad B m n G) ∧
      ¬ (J.yes n (pad B m n G) ↔ Graph.has B n (pad B m n G) (max 2 ℓ+1)) := by
  obtain ⟨N,h⟩ := Inputs.fixed_error.{0} ℓ
  refine ⟨N,fun B n m J hn hm hv hs => ?_⟩
  let K := restrictBoard B n m J
  have he := h B m K hn (restrictBoard_valid B n m J hm hv) hs
  refine ⟨_,he.1,simple_pad B m n _ he.1,fun ha => he.2 ?_⟩
  exact (restrictBoard_support B n m J _ hm hv).symm.trans
    (ha.trans (has_pad B m n _ (max 2 ℓ+1) (by omega) hm))

#print axioms keep_iff
#print axioms restrict_cell
#print axioms source_row_eq
#print axioms restrict_valid
#print axioms restrict_source_bit
#print axioms restrict_source_bits
#print axioms restrictBoard_valid
#print axioms restrictBoard_support
#print axioms prefix_lower
end R2689
