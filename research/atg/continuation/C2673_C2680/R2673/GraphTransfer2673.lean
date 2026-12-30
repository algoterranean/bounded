import ObjectSupport2665
import FeasibleLowerBounds.OliveiraClique

/-! Actual original graph-input board lifted to positive unary arithmetic
source values 0/1. Uniform support of the clipped shared arithmetic DAG;
literal PV₁ existential graph disagreement with fixed clique. -/
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Word Word.Bootstrap Word.Bootstrap.Jerabek
open FeasibleLowerBounds.Internal.Oliveira
open FeasibleLowerBounds.Internal.Restriction
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
namespace R2673
open Link R2665
variable {Γ : List Sort2}
variable (M : VPVModel.{0})

abbrev LiftArgs : List Sort2 := [.num,.num,.str]
def liftSpec : Sigma0BFormula (Matrix.Cell LiftArgs) :=
  .and (.eqNum (.var .here) .zero)
    (.bit (.svar (.there (.there (.there (.there .here))))) (.var (.there .here)))

def liftCore : LFPStrTerm LiftArgs :=
  Matrix.term liftSpec (.var .here) (.var (.there .here))

def liftTerm (v n : LFPNumTerm Γ) (S : LFPStrTerm Γ) : LFPStrTerm Γ :=
  (Sub.pushN v (Sub.pushN n (Sub.pushS S Sub.empty))).strT liftCore

def liftData (v n : M.Num) (S : M.Str) : Context M LiftArgs :=
  ScopedEnv.cons v (ScopedEnv.cons n (Count.on M S))

def liftBank (v n : M.Num) (S : M.Str) : M.Str :=
  Matrix.make M liftSpec (liftData M v n S) v n

theorem liftTerm_spec (v n : LFPNumTerm Γ) (S : LFPStrTerm Γ) (ρ : Context M Γ) :
    (liftTerm v n S).eval M.toLFPInterp ρ =
      liftBank M (v.eval M.toLFPInterp ρ) (n.eval M.toLFPInterp ρ) (S.eval M.toLFPInterp ρ) := by
  let σ := (((Sub.empty_match M ρ).pushS S).pushN n).pushN v
  rw [liftTerm,σ.evalS,liftCore,Matrix.term_spec]
  rfl

theorem lift_cell (v n : M.Num) (S : M.Str) {i j : M.Num}
    (hi : M.lt i n) (hj : M.lt j v) :
    M.bit (row M (liftBank M v n S) v i) j ↔ j = M.zero ∧ M.bit S i := by
  rw [entry,and_iff_right hj,liftBank,Matrix.at_cell _ _ _ _ _ hi hj]
  rfl

theorem single_bit_row (S : M.Str) (i : M.Num) :
    Signal.on M (row M S M.one i) ↔ M.bit S i := by
  rw [Signal.on,entry,coord,mulOne M,M.b3,and_iff_right (Signal.zero_lt M)]

theorem lift_support (v n : M.Num) (S : M.Str) (hv : v ≠ M.zero)
    {i : M.Num} (hi : M.lt i n) :
    rel M (row M S M.one i) (row M (liftBank M v n S) v i) := by
  rw [rel,single_bit_row]
  constructor
  · intro hb he
    have hh := (lift_cell M v n S hi ((positive_iff M v).mpr hv)).mpr ⟨rfl,hb⟩
    exact (M.l1 _ _ hh).2 he.symm
  · intro hn
    by_contra hb
    apply hn
    have hh := leFromBits M (X := row M (liftBank M v n S) v i) (n := M.zero) (fun j hj => by
      have hlt := ((entry M _ _ _ _).mp hj).1
      exact (hb ((lift_cell M v n S hi hlt).mp hj).2).elim)
    exact M.b7 _ _ hh (M.b9 _)

variable (J : Board M) (w v : M.Num) (G : M.Str)
def leftBool := Source.bits M w J.left G (M.add J.D.H M.one)
def rightBool := Source.bits M w J.right G J.D.H
def leftArith := liftBank M v (M.add J.D.H M.one) (leftBool M J w G)
def rightArith := liftBank M v J.D.H (rightBool M J w G)

def boardArith : Prop :=
  M.len (J.D.out v (leftArith M J w v G)
      (arithRun M J.D v (leftArith M J w v G) (rightArith M J w v G))) ≠ M.zero

theorem board_support (hv : v ≠ M.zero) : J.yes w G ↔ boardArith M J w v G := by
  apply out_support M J.D v _ _ _ _ hv
  exact ⟨fun i hi => lift_support M v _ _ hv ((M.b11 _ _).mp hi),
    fun i hi => lift_support M v _ _ hv hi⟩

theorem board_lower (ℓ : ℕ) : ∃ N : ℕ, ∀ (B : VPVModel.{0}) (n cap : B.Num) (K : Board B),
    cap ≠ B.zero → B.le (Small.num B N) n → K.valid n → B.le K.D.H (Descent.pow B n ℓ) →
    ∃ E : B.Str, Graph.simple B n E ∧ ¬ (boardArith B K n cap E ↔ Graph.has B n E (max 2 ℓ+1)) := by
  obtain ⟨N,h⟩ := Inputs.fixed_error.{0} ℓ
  refine ⟨N,fun B n cap K hc hn hk hs => ?_⟩
  have he := h B n K hn hk hs
  refine ⟨_,he.1,fun hyes => he.2 ((board_support B K n cap _ hc).trans hyes)⟩

/-- Raw literal eleven-word context: existential graph, cap marker and the
original nine circuit words. The arithmetic inputs are not arbitrary oracles:
their term reads the actual graph bit/source of each original circuit port. -/
abbrev TenArgs : List Sort2 := .str :: Inputs.Args
abbrev ElevenArgs : List Sort2 := .str :: TenArgs

def shiftP : Sub Inputs.Args TenArgs := Sub.lift (fun i => .there i)
def shiftQ : Sub Inputs.Args ElevenArgs := Sub.lift (fun i => .there (.there i))

def capPrem : LFPNumTerm TenArgs := .len (.svar .here)
def premise (ℓ N : ℕ) : OpenFormula TenArgs :=
  .and (.not (.eqNum capPrem .zero)) (shiftP.propT (Binary.premise ℓ N))

def capWord : LFPNumTerm ElevenArgs := .len (.svar (.there .here))
def nWord : LFPNumTerm ElevenArgs := shiftQ.natT Inputs.width
def gWord : LFPStrTerm ElevenArgs := .svar .here

def desc : Description ElevenArgs :=
  ⟨shiftQ.natT Inputs.desc.H,shiftQ.strT Inputs.tag,shiftQ.strT Inputs.left,shiftQ.strT Inputs.right,
    shiftQ.strT Inputs.firstOn,shiftQ.strT Inputs.firstSet,shiftQ.strT Inputs.secondOn,shiftQ.strT Inputs.secondSet⟩

def firstBits := Source.bitsTerm nWord (.add desc.H .one) desc.leftOn desc.leftSet gWord
def secondBits := Source.bitsTerm nWord desc.H desc.rightOn desc.rightSet gWord

def firstArith := liftTerm capWord (.add desc.H .one) firstBits
def secondArith := liftTerm capWord desc.H secondBits

def actualArithmeticTrace :=
  Fold.term arithOps desc.H capWord desc.tag desc.L desc.R firstArith secondArith Sub.empty

def outputTerm :=
  Wire.portTerm desc.H capWord desc.L firstArith actualArithmeticTrace desc.H

def arithYes : OpenFormula ElevenArgs := .not (.eqNum (.len outputTerm) .zero)
def mismatch (k : ℕ) : OpenFormula ElevenArgs :=
  .and (Graph.simpleTest nWord gWord) (.not (Flip.eqv arithYes (Graph.test k nWord gWord)))

def sentence (ℓ k N : ℕ) := lower (premise ℓ N) (mismatch k)

variable (η : Context M Inputs.Args) (C : M.Str)
local notation "E" => M.toLFPInterp
local notation "ηp" => ScopedEnv.cons C η
local notation "ηq" => ScopedEnv.cons G (ScopedEnv.cons C η)
local notation "b" => Inputs.desc.read M η
local notation "n" => Inputs.width.eval E η

theorem premise_iff (ℓ N : ℕ) : (premise ℓ N).Realize E ηp ↔
    M.len C ≠ M.zero ∧ M.le (Small.num M N) n ∧ (b).valid n ∧ M.le (b).D.H (Descent.pow M n ℓ) := by
  have h : shiftP.Matches E ηp η := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [premise,OpenFormula.Realize,capPrem,LFPNumTerm.eval]
  exact and_congr Iff.rfl ((h.realize _).trans (Binary.premise_iff M η ℓ N))

theorem read_desc : desc.read M ηq = b := by
  have h : shiftQ.Matches E ηq η := ⟨fun _ => rfl,fun _ => rfl⟩
  simp only [Description.read,desc,Inputs.desc,h.evalN,h.evalS]

theorem firstBits_spec : firstBits.eval E ηq = leftBool M b n G := by
  rw [firstBits,Source.bits_spec]
  rfl

theorem secondBits_spec : secondBits.eval E ηq = rightBool M b n G := by
  rw [secondBits,Source.bits_spec]
  rfl

theorem firstArith_spec : firstArith.eval E ηq = leftArith M b n (M.len C) G := by
  rw [firstArith,liftTerm_spec,firstBits_spec]
  rfl

theorem secondArith_spec : secondArith.eval E ηq = rightArith M b n (M.len C) G := by
  rw [secondArith,liftTerm_spec,secondBits_spec]
  rfl

theorem trace_spec : actualArithmeticTrace.eval E ηq =
    arithRun M (b).D (M.len C) (leftArith M b n (M.len C) G) (rightArith M b n (M.len C) G) := by
  unfold actualArithmeticTrace arithRun
  rw [Fold.term_spec _ _ _ _ _ _ _ _ _ _ _ (Sub.empty_match M (show Context M ElevenArgs from ηq)),firstArith_spec,secondArith_spec]
  rfl

theorem arithYes_spec : arithYes.Realize E ηq ↔ boardArith M b n (M.len C) G := by
  simp only [arithYes,OpenFormula.Realize,LFPNumTerm.eval,outputTerm,Wire.port_spec,firstArith_spec,trace_spec]
  rfl

theorem mismatch_iff (k : ℕ) : (mismatch k).Realize E ηq ↔
    Graph.simple M n G ∧ ¬(boardArith M b n (M.len C) G ↔ Graph.has M n G k) := by
  simp only [mismatch,OpenFormula.Realize,Graph.simpleTest_iff,Flip.eqv_iff,arithYes_spec,Graph.test_spec]
  rfl

theorem arith_proof (ℓ : ℕ) : ∃ N : ℕ, Bound (sentence ℓ (max 2 ℓ + 1) N) := by
  obtain ⟨N,h⟩ := board_lower ℓ
  refine ⟨N,finish (derive _ _ (by simp [TenArgs,Inputs.Args]) ?_)⟩
  intro B ρ hp
  -- Decompose the actual ten-word context into its cap and original circuit.
  let C : B.Str := ρ .here
  let ξ : Context B Inputs.Args := ⟨fun i => ρ (.there i)⟩
  have hr : ρ = (ScopedEnv.cons (D := SortCarrier B.Num B.Str) (i := .str) C ξ : Context B TenArgs) := by
    ext s i
    cases i <;> rfl
  rw [hr] at hp ⊢
  obtain ⟨hc,hn,hv,hs⟩ := (premise_iff B ξ C ℓ N).mp hp
  obtain ⟨G,hG⟩ := h B _ _ _ hc hn hv hs
  exact ⟨G,(mismatch_iff B G ξ C _).mpr hG⟩

#print axioms liftTerm_spec
#print axioms lift_cell
#print axioms lift_support
#print axioms board_support
#print axioms board_lower
#print axioms arithYes_spec
#print axioms mismatch_iff
#print axioms arith_proof
end R2673
