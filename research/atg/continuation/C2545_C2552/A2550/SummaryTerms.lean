import Lean
namespace ATG.SummaryTerms2550

/-- Fixed finite term syntax. A global summary is a real value of the
actual arguments, not a new free query at every output address. -/
inductive Expr where
  | atom (i : Nat)
  | short (f : Nat) (a b : Expr)
  | loc (f : Nat) (a b : Expr)
  | summarized (f : Nat) (a b : Expr)

def eval {W : Type} (input : Nat → W)
    (short loc : Nat → W → W → W)
    (summary : Nat → W → W → W)
    (decode : Nat → W → W → W → W) : Expr → W
  | .atom i => input i
  | .short f a b => short f (eval input short loc summary decode a)
                            (eval input short loc summary decode b)
  | .loc f a b => loc f (eval input short loc summary decode a)
                            (eval input short loc summary decode b)
  | .summarized f a b =>
      let x := eval input short loc summary decode a
      let y := eval input short loc summary decode b
      decode f x y (summary f x y)

/-- All fixed term values remain compact when short outputs are
compact, loc maps preserve compactness, and the actual global
summary is compact independently of how it was obtained. -/
theorem compact_terms {W : Type} (Compact : W → Prop) (input : Nat → W)
    (short loc : Nat → W → W → W)
    (summary : Nat → W → W → W)
    (decode : Nat → W → W → W → W)
    (hinput : ∀ i,Compact (input i))
    (hshort : ∀ f a b,Compact (short f a b))
    (hlocal : ∀ f a b,Compact a → Compact b → Compact (loc f a b))
    (hsummary : ∀ f a b,Compact (summary f a b))
    (hdecode : ∀ f a b d,Compact a → Compact b → Compact d →
      Compact (decode f a b d))
    (e : Expr) :
    Compact (eval input short loc summary decode e) := by
  induction e with
  | atom i => exact hinput i
  | short f a b ih1 ih2 =>
    exact hshort f _ _
  | loc f a b ih1 ih2 =>
    exact hlocal f _ _ ih1 ih2
  | summarized f a b ih1 ih2 =>
    exact hdecode f _ _ _ ih1 ih2 (hsummary f _ _)

/-- Replacing global summary by its actual once-computed value changes
no output. There is no assumption on the cost of computing that value. -/
theorem hardwire_summary {W : Type}
    (summary : Nat → W → W → W) (decode : Nat → W → W → W → W)
    (f : Nat) (x y d : W) (h : d=summary f x y) :
    decode f x y d=decode f x y (summary f x y) := by rw [h]

def readBit (d : List Bool) (j : Nat) : Bool := d[j]?.getD false

theorem hardwire_bit (summary hardwired : List Bool) (h : hardwired=summary)
    (j : Nat) : readBit hardwired j=readBit summary j := by rw [h]

/-- Ordinary cost aggregation of loc operations after summaries
are supplied: global summary generation is not counted as a bit query. -/
theorem bit_budget (B a b q t : Nat)
    (hq : q≤B^a) (ht : t≤B^b) :
    q*t≤B^(a+b) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hq ht

/-- Full list memo keeps actual code equality on repeated targets. -/
def memo {Y Z : Type} [DecidableEq Y] (L : List (Y×Z)) (y : Y) : Option Z :=
  match L with
  | [] => none
  | (a,z)::xs => if y=a then some z else memo xs y

theorem memo_cons_preserve {Y Z : Type} [DecidableEq Y]
    (L : List (Y×Z)) (a y : Y) (z w : Z)
    (h : memo L y=some w) (hn : memo L a=none) :
    memo ((a,z)::L) y=some w := by
  have hne : y≠a := by
    intro he
    subst a
    rw [h] at hn
    contradiction
  simp [memo,hne,h]

theorem memo_fresh {Y Z : Type} [DecidableEq Y]
    (L : List (Y×Z)) (a : Y) (z : Z) :
    memo ((a,z)::L) a=some z := by simp [memo]

#print axioms compact_terms
#print axioms hardwire_summary
#print axioms hardwire_bit
#print axioms bit_budget
#print axioms memo_cons_preserve
#print axioms memo_fresh
end ATG.SummaryTerms2550
