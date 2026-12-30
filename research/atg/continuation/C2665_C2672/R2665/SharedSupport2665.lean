import FeasibleLowerBounds.Signal
import FeasibleLowerBounds.Product
import FeasibleLowerBounds.Numerals

/-! Actual variable-size shared DAG in the archived VPV Fold scan.
Arithmetic row values are unary length markers clipped to a positive paid
row width. The clipping fixes zero/nonzero. Exact numerical evaluation is
claimed only for a separately checked row cap. -/

open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
namespace R2665
open Link
variable (M : VPVModel.{0})

theorem add_support (x y : M.Num) : M.add x y ≠ M.zero ↔ x ≠ M.zero ∨ y ≠ M.zero := by
  constructor
  · intro h
    by_cases hx : x = M.zero
    · right
      intro hy
      exact h (by rw [hx,hy,M.b3])
    · exact Or.inl hx
  · intro h e
    rcases h with hx|hy
    · apply hx
      have hh := M.b8 x y
      rw [e] at hh
      exact M.b7 _ _ hh (M.b9 _)
    · apply hy
      have hh := M.b8 y x
      rw [addComm M y x,e] at hh
      exact M.b7 _ _ hh (M.b9 _)

theorem mul_support (x y : M.Num) : M.mul x y ≠ M.zero ↔ x ≠ M.zero ∧ y ≠ M.zero := by
  constructor
  · intro h
    constructor
    · intro hx; exact h (by rw [hx,zeroMul])
    · intro hy; exact h (by rw [hy,M.b5])
  · rintro ⟨hx,hy⟩ e
    have hh := mulMonoL M x (one_le M hy)
    rw [mulOne M x,e] at hh
    exact hx (M.b7 _ _ hh (M.b9 _))

def lhsNum : LFPNumTerm [.str,.str] := .len (.svar .here)
def rhsNum : LFPNumTerm [.str,.str] := .len (.svar (.there .here))
def arithNum (d : Bool) : LFPNumTerm [.str,.str] :=
  if d then .mul lhsNum rhsNum else .add lhsNum rhsNum

def arithOps : Fold.Ops [] := fun d => Partial.ones (arithNum d)

def opVal (d : Bool) (x y : M.Num) : M.Num :=
  if d then M.mul x y else M.add x y

theorem arith_bits (d : Bool) (X Y : M.Str) (i : M.Num) :
    M.bit (Fold.operate arithOps ScopedEnv.empty d X Y) i ↔
      M.lt i (opVal M d (M.len X) (M.len Y)) := by
  cases d <;> simp only [Fold.operate,arithOps,Partial.ones,arithNum,opVal,lhsNum,rhsNum,
    LFPStrTerm.eval,M.compStr_bit,OpenFormula.Realize,LFPNumTerm.eval,and_true] <;> rfl

theorem arith_len (d : Bool) (X Y : M.Str) :
    M.len (Fold.operate arithOps ScopedEnv.empty d X Y) =
      opVal M d (M.len X) (M.len Y) :=
  lenOnes M (arith_bits M d X Y)

theorem positive_iff (a : M.Num) : M.lt M.zero a ↔ a ≠ M.zero :=
  ⟨fun h => Ne.symm h.2,fun h => ⟨M.b9 _,Ne.symm h⟩⟩

theorem clipped_support (v : M.Num) (hv : v ≠ M.zero) (d : Bool) (X Y : M.Str) :
    M.len (Register.get M v (Fold.operate arithOps ScopedEnv.empty d X Y)) ≠ M.zero ↔
       Raw.gate d (M.len X ≠ M.zero) (M.len Y ≠ M.zero) := by
  have hb (i : M.Num) : M.bit (Register.get M v (Fold.operate arithOps ScopedEnv.empty d X Y)) i ↔
      M.lt i v ∧ M.lt i (opVal M d (M.len X) (M.len Y)) := by
    have he : M.bit (Register.get M v (Fold.operate arithOps ScopedEnv.empty d X Y)) i ↔
        M.lt i v ∧ M.bit (Fold.operate arithOps ScopedEnv.empty d X Y) i :=
      M.compStr_bit _ _ _ _
    rw [he,arith_bits M]
  have h : M.len (Register.get M v (Fold.operate arithOps ScopedEnv.empty d X Y)) ≠ M.zero ↔
      opVal M d (M.len X) (M.len Y) ≠ M.zero := by
    constructor
    · intro hn hz
      apply hn
      have hle := leFromBits M (X := Register.get M v (Fold.operate arithOps ScopedEnv.empty d X Y))
        (n := M.zero) (fun i hi => by
          have hh := (hb i).mp hi
          rw [hz] at hh
          exact hh.2)
      exact M.b7 _ _ hle (M.b9 _)
    · intro hn he
      have hbit := (hb M.zero).mpr ⟨(positive_iff M v).mpr hv,(positive_iff M _).mpr hn⟩
      exact (M.l1 _ _ hbit).2 he.symm
  rw [h]
  cases d
  · exact add_support M _ _
  · exact mul_support M _ _

def arithRun (D : Net M) (v : M.Num) (X Y : M.Str) :=
  Fold.run arithOps D v X Y ScopedEnv.empty

def rel (S T : M.Str) : Prop := Signal.on M S ↔ M.len T ≠ M.zero

theorem open_relation (v : M.Num) (S T : M.Str) :
    Definable M (fun i => rel M (row M S M.one i) (row M T v i)) := by
  let Γ := [Sort2.num,.num,.str,.str]
  let i := LFPNumTerm.var (Γ := Γ) .here
  let w := LFPNumTerm.var (Γ := Γ) (.there .here)
  let X := LFPStrTerm.svar (Γ := Γ) (.there (.there .here))
  let Y := LFPStrTerm.svar (Γ := Γ) (.there (.there (.there .here)))
  let p := OpenFormula.bit (rowTerm X .one i) .zero
  let q := OpenFormula.not (.eqNum (.len (rowTerm Y w i)) .zero)
  let ρ : Context M [.num,.str,.str] :=
    ScopedEnv.cons v (ScopedEnv.cons S (Count.on M T))
  refine ⟨_,ρ,.and (.imp p q) (.imp q p),fun j => ?_⟩
  simp only [OpenFormula.Realize,rowTerm_spec,p,q,LFPNumTerm.eval,LFPStrTerm.eval]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

variable (D : Net M) (v : M.Num) (X Y U V : M.Str)

def inputRel :=
  (∀ i, M.le i D.H → rel M (row M U M.one i) (row M X v i)) ∧
  (∀ i, M.lt i D.H → rel M (row M V M.one i) (row M Y v i))

/-- The two actual internal scans agree in support at every gate. No
assumption that the circuit height is a standard integer. -/
theorem all_rows (hv : v ≠ M.zero) (hs : inputRel M D v X Y U V) :
    ∀ i, M.lt i D.H →
      rel M (row M (Signal.run M D U V) M.one i) (row M (arithRun M D v X Y) v i) := by
  let S := Signal.run M D U V
  let T := arithRun M D v X Y
  change ∀ i, M.lt i D.H → rel M (row M S M.one i) (row M T v i)
  apply strong M (open_relation M v S T) D.H
  intro i hi ih
  have hl := Wire.relate M D.H M.one D.L U S i v X T (rel M) ih (hs.1 i hi.1)
  have hr := Wire.relate M D.H M.one D.R V S i v Y T (rel M) ih (hs.2 i hi)
  change rel M (D.lhs M.one U S i) (D.lhs v X T i) at hl
  change rel M (D.rhs M.one V S i) (D.rhs v Y T i) at hr
  have ha := Fold.equation arithOps D v X Y ScopedEnv.empty hi
  change row M T v i = Register.get M v
      (Fold.operate arithOps ScopedEnv.empty (D.op i) (D.lhs v X T i) (D.rhs v Y T i)) at ha
  change Signal.gate M D U V i ↔ M.len (row M T v i) ≠ M.zero
  rw [Signal.equation M D U V hi,ha,clipped_support M v hv]
  cases hd : D.op i
  · exact or_congr hl hr
  · exact and_congr hl hr

theorem out_support (hv : v ≠ M.zero) (hs : inputRel M D v X Y U V) :
    Signal.accept M D U V ↔ M.len (D.out v X (arithRun M D v X Y)) ≠ M.zero :=
  Wire.relate M D.H M.one D.L U (Signal.run M D U V) D.H v X (arithRun M D v X Y)
    (rel M) (all_rows M D v X Y U V hv hs) (hs.1 _ (reflN _ _))

/-- Under the actual paid local cap, a computed row is the exact arithmetic
operation, not just a support or a clipped simulation. -/
theorem paid_row {i : M.Num} (hi : M.lt i D.H)
    (hcap : let T := arithRun M D v X Y
      M.le (opVal M (D.op i) (M.len (D.lhs v X T i)) (M.len (D.rhs v Y T i))) v) :
    let T := arithRun M D v X Y
    M.len (row M T v i) = opVal M (D.op i) (M.len (D.lhs v X T i)) (M.len (D.rhs v Y T i)) := by
  let T := arithRun M D v X Y
  have he := Fold.exact_row arithOps D v X Y ScopedEnv.empty hi (by
    change M.le (M.len (Fold.operate arithOps ScopedEnv.empty (D.op i)
      (D.lhs v X T i) (D.rhs v Y T i))) v
    rw [arith_len M]
    exact hcap)
  change row M T v i = _ at he
  change M.len (row M T v i) = _
  rw [he,arith_len M]


/-- Project a paid string bank of numeric values into a one-bit source bank. -/
def flagTest : OpenFormula [.num,.num,.str] :=
  .not (.eqNum (.len (rowTerm (.svar (.there (.there .here))) (.var (.there .here)) (.var .here))) .zero)

def flagData (width : M.Num) (T : M.Str) : Context M [.num,.str] :=
  ScopedEnv.cons width (Count.on M T)

def flagsTerm (width count : LFPNumTerm Γ) (T : LFPStrTerm Γ) : LFPStrTerm Γ :=
  .compStr (.var .here) (skip.propT flagTest)
    (.consNum count (.consNum width (.consStr T .nil)))

def flags (width count : M.Num) (T : M.Str) :=
  Mark.flags M flagTest (flagData M width T) count

theorem flagsTerm_spec (width count : LFPNumTerm Γ) (T : LFPStrTerm Γ) (ρ : Context M Γ) :
    (flagsTerm width count T).eval M.toLFPInterp ρ =
      flags M (width.eval M.toLFPInterp ρ) (count.eval M.toLFPInterp ρ) (T.eval M.toLFPInterp ρ) := rfl

theorem flag_at (width count : M.Num) (T : M.Str) {i : M.Num} (hi : M.lt i count) :
    rel M (row M (flags M width count T) M.one i) (row M T width i) := by
  unfold rel Signal.on
  rw [entry,coord,mulOne M, M.b3,and_iff_right (Signal.zero_lt M),flags,Mark.bit,and_iff_right hi]
  simp only [flagTest,OpenFormula.Realize,rowTerm_spec,LFPNumTerm.eval,LFPStrTerm.eval]
  rfl

theorem projected_inputs :
    inputRel M D v X Y
      (flags M v (M.add D.H M.one) X) (flags M v D.H Y) :=
  ⟨fun i hi => flag_at M _ _ _ ((M.b11 _ _).mp hi),fun i hi => flag_at M _ _ _ hi⟩

theorem projected_output (hv : v ≠ M.zero) :
    Signal.accept M D (flags M v (M.add D.H M.one) X) (flags M v D.H Y) ↔
      M.len (D.out v X (arithRun M D v X Y)) ≠ M.zero :=
  out_support M D v X Y _ _ hv (projected_inputs M D v X Y)

#print axioms flagsTerm_spec
#print axioms flag_at
#print axioms projected_inputs
#print axioms projected_output

#print axioms arith_bits
#print axioms arith_len
#print axioms clipped_support
#print axioms open_relation
#print axioms all_rows
#print axioms out_support
#print axioms paid_row
end R2665
