import FormedConcat2445
import CheckArithmetic
import CheckHelpers
import PaperII

/-! Actual formed encoding of a historical literal. The unary name is
printed as exactly name+1 three-bit stroke tokens. A paid bit-length
clock bounds the number of repetitions; no arbitrary unary runtime
exponent, word-output oracle, or fixed-width aliasing. -/
namespace ATG.PaperII.FormedLiteral2445
open ATG.C2438 ATG.C2430 G2436
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration
open ATG.BinaryPVSelect ATG.BinaryPVProof
open ATG.PaperII.FormedConcat2445
open ATG.AdviceNative2431
open ATG.PaperII
noncomputable section

def constWord {n : Nat} (w : Word) : Term n := num (markNum w)
theorem constWord_exact {n : Nat} (w : Word) (x : Args n) :
    evalTerm (constWord w) x = markNum w := num_exact _ _

theorem constant_stream (w : Word) (k : Nat) :
    rowStream (fun _=>w) k = (List.replicate k w).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rowStream,ih,List.replicate_succ']
    simp

def strokeTerm {n : Nat} (clock : Term n) : Term n :=
  concatTerm (.compose (constWord tokenStroke)) clock (cClock 3)

theorem strokeTerm_exact {n : Nat} (clock : Term n) (x : Args n) :
    evalTerm (strokeTerm clock) x =
      markNum ((List.replicate (evalTerm clock x).size tokenStroke).flatten) := by
  rw [←constant_stream]
  apply concatTerm_exact
  · intro j
    exact constWord_exact _ _
  · intro j
    rw [cClock_exact]
    decide

def signTerm {n : Nat} (positive : Term n) : Term n :=
  chooseT positive (constWord tokenPos) (constWord tokenNeg)

theorem signTerm_exact {n : Nat} (positive : Term n) (x : Args n) :
    evalTerm (signTerm positive) x =
      markNum (if evalTerm positive x = 0 then tokenNeg else tokenPos) := by
  rw [signTerm,chooseTerm_exact]
  simp only [constWord_exact]
  split <;> rfl

def literalTerm {n : Nat} (name positive cap : Term n) : Term n :=
  appendT (appendT (signTerm positive) (strokeTerm (prefixTerm cap (succ name))))
    (constWord tokenEnd)

theorem literalTerm_exact {n : Nat} (name positive cap : Term n) (x : Args n)
    (hcap : evalTerm name x+1 ≤ (evalTerm cap x).size) :
    evalTerm (literalTerm name positive cap) x =
      markNum (encodeLiteral ⟨evalTerm name x,decide (evalTerm positive x ≠ 0)⟩) := by
  unfold literalTerm
  have hs := strokeTerm_exact (prefixTerm cap (succ name)) x
  have hn : (evalTerm (prefixTerm cap (succ name)) x).size = evalTerm name x+1 := by
    rw [prefixTerm_exact]
    change (G2420.pref (evalTerm cap x) (evalTerm name x+1)).size = _
    rw [G2428.size_bits,G2420.pref,bits_div_pow,←G2428.size_bits]
    omega
  rw [hn] at hs
  have hp := signTerm_exact positive x
  have hq := appendT_exact (signTerm positive) (strokeTerm (prefixTerm cap (succ name))) x _ _ hp hs
  have he := appendT_exact _ (constWord tokenEnd) x _ _ hq (constWord_exact _ _)
  rw [he]
  congr 1
  unfold encodeLiteral
  by_cases h : evalTerm positive x = 0 <;> simp [h]

/-- A fixed-length clause template with fully formed literal name and sign
    selectors. Each variable address is paid by the same unary cap. -/
def clauseInterior {n : Nat} (cap : Term n) : List (Term n × Term n) → Term n
  | [] => constWord []
  | (a,b)::xs => appendT (literalTerm a b cap) (clauseInterior cap xs)

def clauseTerm {n : Nat} (cap : Term n) (ls : List (Term n × Term n)) : Term n :=
  appendT (appendT (constWord tokenOpen) (clauseInterior cap ls)) (constWord tokenClose)

def evalLiteral {n : Nat} (x : Args n) (l : Term n × Term n) : Literal :=
  ⟨evalTerm l.1 x,decide (evalTerm l.2 x≠0)⟩

theorem clauseInterior_exact {n : Nat} (cap : Term n) (ls : List (Term n × Term n))
    (x : Args n) (h : ∀ l∈ls,evalTerm l.1 x+1 ≤ (evalTerm cap x).size) :
    evalTerm (clauseInterior cap ls) x = markNum ((ls.map (fun l=>encodeLiteral (evalLiteral x l))).flatten) := by
  induction ls with
  | nil => exact constWord_exact _ _
  | cons l ls ih =>
    rcases l with ⟨a,b⟩
    have hl := literalTerm_exact a b cap x (h (a,b) (by simp))
    have ht := ih (fun l hm=>h l (by simp [hm]))
    exact appendT_exact _ _ x _ _ hl ht

theorem clauseTerm_exact {n : Nat} (cap : Term n) (ls : List (Term n × Term n))
    (x : Args n) (h : ∀ l∈ls,evalTerm l.1 x+1 ≤ (evalTerm cap x).size) :
    evalTerm (clauseTerm cap ls) x = markNum (encodeClause (ls.map (evalLiteral x))) := by
  unfold clauseTerm encodeClause
  have hh := clauseInterior_exact cap ls x h
  have he := appendT_exact (constWord tokenOpen) (clauseInterior cap ls) x _ _
    (constWord_exact _ _) hh
  have ht := appendT_exact _ (constWord tokenClose) x _ _ he (constWord_exact _ _)
  simpa [List.map_map,Function.comp_def,List.append_assoc] using ht

#print axioms constWord_exact
#print axioms constant_stream
#print axioms strokeTerm_exact
#print axioms signTerm_exact
#print axioms literalTerm_exact
#print axioms clauseInterior_exact
#print axioms clauseTerm_exact
end
end ATG.PaperII.FormedLiteral2445
