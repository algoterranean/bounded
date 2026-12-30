import BinaryPVOpenInduction
import BinaryPVComprehensionExact

/-! Exact fixed-width Boolean verifier semantics for every literal formed
open binary PV matrix. The fixed-width certificates are bit strings and
the accepted predicate includes the actual term bound. -/
namespace ATG.PaperII.StrictWidth2429
open ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVCut ATG.BinaryPVComprehensionExact

noncomputable section

def matrixCheck {n : Nat} (x : Args n) : OpenFormula n → Bool
  | .falsum => false
  | .eq a b => decide (evalTerm a x = evalTerm b x)
  | .le a b => decide (evalTerm a x ≤ evalTerm b x)
  | .not p => !(matrixCheck x p)
  | .and p q => matrixCheck x p && matrixCheck x q
  | .or p q => matrixCheck x p || matrixCheck x q
  | .imp p q => !(matrixCheck x p) || matrixCheck x q

theorem matrixCheck_exact {n : Nat} (x : Args n) (p : OpenFormula n) :
    matrixCheck x p = true ↔ standardEval x p := by
  induction p with
  | falsum => simp [matrixCheck,standardEval]
  | eq a b => simp [matrixCheck,standardEval]
  | le a b => simp [matrixCheck,standardEval]
  | not p ih => cases h : matrixCheck x p <;> simp_all [matrixCheck,standardEval]
  | and p q hp hq => simp [matrixCheck,standardEval,hp,hq]
  | or p q hp hq => simp [matrixCheck,standardEval,hp,hq]
  | imp p q hp hq => cases h : matrixCheck x p <;> simp_all [matrixCheck,standardEval]

theorem decode_append_zeros (a : List Bool) (k : Nat) :
    decodeBits (a ++ List.replicate k false) = decodeBits a := by
  induction a with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,decodeBits] at ih ⊢
                   exact ih
  | cons b a ih => simp [decodeBits,ih]

def fixedWord (d y : Nat) : List Bool :=
  y.bits ++ List.replicate (d-y.bits.length) false

theorem fixedWord_exact (d y : Nat) (hy : y.bits.length ≤ d) :
    (fixedWord d y).length = d ∧ decodeBits (fixedWord d y) = y := by
  constructor
  · simp [fixedWord]; omega
  · rw [fixedWord,decode_append_zeros,decode_bits]

def strictCheck {n : Nat} (t : Term n) (p : OpenFormula (n+1)) (x : Args n)
    (d : Nat) (w : List Bool) : Bool :=
  decide (w.length = d) && decide (decodeBits w ≤ evalTerm t x) &&
    matrixCheck (push (decodeBits w) x) p

theorem strictCheck_exact {n : Nat} (t : Term n) (p : OpenFormula (n+1))
    (x : Args n) (d : Nat) (w : List Bool) :
    strictCheck t p x d w = true ↔
    (w.length = d ∧ decodeBits w ≤ evalTerm t x ∧ standardEval (push (decodeBits w) x) p) := by
  simp [strictCheck,matrixCheck_exact,and_assoc]

/-- Every bounded numerical witness fits a width of at least the bit
    length of the bound. Conversely any accepted padded witness decodes
    to a true bounded witness of the exact formed matrix. -/
theorem strict_fixed_width_exact {n : Nat} (t : Term n) (p : OpenFormula (n+1))
    (x : Args n) (d : Nat) (hd : (evalTerm t x).bits.length ≤ d) :
    (∃ y : Nat, y ≤ evalTerm t x ∧ standardEval (push y x) p) ↔
    ∃ w : List Bool, w.length = d ∧ strictCheck t p x d w = true := by
  constructor
  · rintro ⟨y,hy,hp⟩
    have hsize : y.bits.length ≤ (evalTerm t x).bits.length := by
      simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hy
    obtain ⟨hlen,hdec⟩ := fixedWord_exact d y (hsize.trans hd)
    refine ⟨fixedWord d y,hlen,(strictCheck_exact t p x d _).mpr ?_⟩
    rw [hdec]
    exact ⟨hlen,hy,hp⟩
  · rintro ⟨w,hw,hcheck⟩
    exact ⟨decodeBits w,((strictCheck_exact t p x d w).mp hcheck).2⟩

/-- An actual polynomial expression in total input width. The code
    constructors below calculate a fixed expression from the formed syntax. -/
inductive PolyExpr where
  | constant : Nat → PolyExpr
  | input : PolyExpr
  | add : PolyExpr → PolyExpr → PolyExpr
  | mul : PolyExpr → PolyExpr → PolyExpr

def PolyExpr.eval (L : Nat) : PolyExpr → Nat
  | .constant c => c
  | .input => L
  | .add a b => a.eval L + b.eval L
  | .mul a b => a.eval L * b.eval L

mutual
def codeEnvelope : {n : Nat} → Code n → (Fin n → PolyExpr) → PolyExpr
  | _,.zero,_ => .constant 0
  | _,.succ,q => .add (q 0) (.constant 1)
  | _,.add,q => .add (.add (q 0) (q 1)) (.constant 1)
  | _,.mul,q => .add (q 0) (q 1)
  | _,.len,q => q 0
  | _,.msp,q => q 0
  | _,.smash,q => .add (.mul (q 0) (q 1)) (.constant 1)
  | _,.compose t,q => termEnvelope t q
  | _,.notation _ _ _ b,q => codeEnvelope b q

def termEnvelope : {n : Nat} → Term n → (Fin n → PolyExpr) → PolyExpr
  | _,.var i,q => q i
  | _,.app c ts,q => codeEnvelope c (fun j => termEnvelope (ts j) q)
end

mutual
theorem codeEnvelope_sound : {n : Nat} → (c : Code n) → (q : Fin n → PolyExpr) →
    (L : Nat) → (x : Args n) → (∀ j, (x j).size ≤ (q j).eval L) →
    (evalCode c x).size ≤ (codeEnvelope c q).eval L
  | _,.zero,_,_,_,_ => by simp [evalCode,codeEnvelope,PolyExpr.eval]
  | _,.succ,q,L,x,h => by
    exact (size_succ_bound _).trans (Nat.add_le_add_right (h 0) 1)
  | _,.add,q,L,x,h => by
    have h0 := h 0; have h1 := h 1
    exact (size_add_bound _ _).trans (by simp [codeEnvelope,PolyExpr.eval]; omega)
  | _,.mul,q,L,x,h => by
    exact (size_mul_bound _ _).trans (Nat.add_le_add (h 0) (h 1))
  | _,.len,q,L,x,h => (size_self_le _).trans (h 0)
  | _,.msp,q,L,x,h => (Nat.size_le_size (Nat.div_le_self _ _)).trans (h 0)
  | _,.smash,q,L,x,h => by
    change (smash (x 0) (x 1)).size ≤ ((q 0).eval L)*((q 1).eval L)+1
    simp [smash,Nat.size_pow]
    exact Nat.mul_le_mul (h 0) (h 1)
  | _,.compose t,q,L,x,h => termEnvelope_sound t q L x h
  | _,.notation g h0 h1 b,q,L,x,h =>
    (Nat.size_le_size (notation_bound g h0 h1 b x)).trans (codeEnvelope_sound b q L x h)

theorem termEnvelope_sound : {n : Nat} → (t : Term n) → (q : Fin n → PolyExpr) →
    (L : Nat) → (x : Args n) → (∀ j, (x j).size ≤ (q j).eval L) →
    (evalTerm t x).size ≤ (termEnvelope t q).eval L
  | _,.var i,q,L,x,h => h i
  | _,.app c ts,q,L,x,h =>
    codeEnvelope_sound c (fun j => termEnvelope (ts j) q) L
      (fun j => evalTerm (ts j) x) (fun j => termEnvelope_sound (ts j) q L x h)
end

/-- Verified uniform bit-width bound for each fixed formed term. The
    external polynomial depends on the syntax and not the numerical input. -/
theorem strict_polynomial_width {n : Nat} (t : Term n) :
    ∃ p : PolyExpr, ∀ L (x : Args n), (∀ j, (x j).bits.length ≤ L) →
      (evalTerm t x).bits.length ≤ p.eval L := by
  refine ⟨termEnvelope t (fun _ => .input),?_⟩
  intro L x hx
  have h := termEnvelope_sound t (fun _ => .input) L x
    (fun j => by simpa [Nat.size_eq_bits_len,PolyExpr.eval] using hx j)
  simpa only [Nat.size_eq_bits_len] using h

#print axioms codeEnvelope_sound
#print axioms termEnvelope_sound
#print axioms strict_polynomial_width
#print axioms matrixCheck_exact
#print axioms decode_append_zeros
#print axioms fixedWord_exact
#print axioms strictCheck_exact
#print axioms strict_fixed_width_exact
end
end ATG.PaperII.StrictWidth2429
