import GrammarVPVBase

/-! Exact universal matrices for arbitrary prior open formulas and base
bound terms, and limited recursion on actual formed functions. -/
namespace ATG.GrammarVPVAxiomSchemas
open ATG.NonstandardStrings ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes ATG.GrammarVPVLanguage ATG.GrammarVPVBase
noncomputable section

def tsubst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : (j : Fin k)→Term dst (ctx j)) :
    {s : Ty}→Term ctx s→Term dst s
  | _,.var j=>sub j
  | _,.app f args=>.app f (fun j=>tsubst sub (args j))

def msubst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : (j : Fin k)→Term dst (ctx j)) : Matrix ctx→Matrix dst
  | .falsum => .falsum
  | .equal a b => .equal (tsubst sub a) (tsubst sub b)
  | .impl a b => .impl (msubst sub a) (msubst sub b)

theorem eval_tsubst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : (j : Fin k)→Term dst (ctx j)) (x : Env dst) {s : Ty} (t : Term ctx s) :
    eval x (tsubst sub t)=eval (fun j=>eval x (sub j)) t := by
  induction t with
  | var => rfl
  | app f ts ih =>
    simp only [tsubst,eval]
    exact congrArg f.run (funext ih)

theorem eval_msubst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : (j : Fin k)→Term dst (ctx j)) (x : Env dst) (p : Matrix ctx) :
    satisfies x (msubst sub p) ↔ satisfies (fun j=>eval x (sub j)) p := by
  induction p with
  | falsum => rfl
  | equal a b => simp only [msubst,satisfies,eval_tsubst]
  | impl a b ha hb => simp only [msubst,satisfies,ha,hb]

def paramTerms {k : Nat} {arg : Fin k→Ty} (j : Fin k) :
    Term (prepend arg) (arg j) := .var j.succ

def indexT {k : Nat} {arg : Fin k→Ty} : Term (prepend arg) Ty.num := .var 0

def boundT {k : Nat} {arg : Fin k→Ty} (t : Base arg) : Term (prepend arg) Ty.num :=
  .app t.op paramTerms

def predicate {k : Nat} {arg : Fin k→Ty} (p : Matrix (prepend arg)) (z : Nat) (x : Env arg) : Prop :=
  satisfies (extend z x) p

def compT {k : Nat} {arg : Fin k→Ty} (p : Matrix (prepend arg)) (t : Base arg) :
    Term (prepend arg) Ty.str :=
  .app (comp (predicate p) t.op) paramTerms

def minT {k : Nat} {arg : Fin k→Ty} (p : Matrix (prepend arg)) (t : Base arg) :
    Term (prepend arg) Ty.num :=
  .app (boundedMin (predicate p) t.op) paramTerms

def replaceIndex {k : Nat} {arg : Fin k→Ty} (a : Term (prepend arg) Ty.num)
    (j : Fin (k+1)) : Term (prepend arg) (prepend arg j) :=
  Fin.cases (motive:=fun j=>Term (prepend arg) (prepend arg j)) a paramTerms j

theorem replaceIndex_eval {k : Nat} {arg : Fin k→Ty} (x : Env (prepend arg))
    (a : Term (prepend arg) Ty.num) :
    (fun j=>eval x (replaceIndex a j))=extend (eval x a) (tail x) := by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j <;> rfl

/-- CN (5.37), literal open formula with a fresh bit index at variable 0. -/
def A537 {k : Nat} {arg : Fin k→Ty} (p : Matrix (prepend arg)) (t : Base arg) :
    Matrix (prepend arg) :=
  Matrix.iff (bitM indexT (compT p t)) (Matrix.conj (ltM indexT (boundT t)) p)

theorem A537_std {k : Nat} {arg : Fin k→Ty} (p : Matrix (prepend arg)) (t : Base arg)
    (x : Env (prepend arg)) : satisfies x (A537 p t) := by
  rw [A537,eval_iff,eval_conj,eval_bit,eval_lt]
  have h := eq537 (predicate p) t.op (tail x) (x 0)
  change rawBit (x 0) ((comp (predicate p) t.op).run (tail x)).val ↔
      (show Nat from x 0)<t.op.run (tail x) ∧ satisfies x p
  unfold predicate at h
  rwa [extend_tail] at h

/-- CN (5.38), literal bound, valid minimizer, and every earlier index
fails. The index substitution is genuine typed syntactic substitution. -/
def A538 {k : Nat} {arg : Fin k→Ty} (p : Matrix (prepend arg)) (t : Base arg) :
    Matrix (prepend arg) :=
  Matrix.conj (leM (minT p t) (boundT t))
    (Matrix.conj (.impl (ltM (minT p t) (boundT t)) (msubst (replaceIndex (minT p t)) p))
      (.impl (ltM indexT (minT p t)) (Matrix.neg p)))

theorem A538_std {k : Nat} {arg : Fin k→Ty} (p : Matrix (prepend arg)) (t : Base arg)
    (x : Env (prepend arg)) : satisfies x (A538 p t) := by
  rw [A538,eval_conj,eval_conj,eval_le]
  simp only [satisfies,Matrix.neg]
  rw [eval_lt,eval_msubst,replaceIndex_eval,eval_lt]
  have h := eq538 (predicate p) t.op (tail x) (x 0)
  change _ ∧ _ ∧ _ at h
  refine ⟨h.1,h.2.1,?_⟩
  intro hz
  have hh:=h.2.2 hz
  unfold predicate at hh
  rwa [extend_tail] at hh

/-- Every concrete schema instance descends, with no need to assume
that arbitrary nonstandard recursion has the intended standard meaning. -/
theorem A537_cut {k : Nat} {arg : Fin k→Ty} (p : Matrix (prepend arg)) (t : Base arg)
    (x : (j : Fin (k+1))→CutCar (prepend arg j)) : csatisfies x (A537 p t) :=
  universal_transfer _ (A537_std p t) x

theorem A538_cut {k : Nat} {arg : Fin k→Ty} (p : Matrix (prepend arg)) (t : Base arg)
    (x : (j : Fin (k+1))→CutCar (prepend arg j)) : csatisfies x (A538 p t) :=
  universal_transfer _ (A538_std p t) x

/-- H's input profile: unary recursion index and old parameters,
then one additional string argument. -/
abbrev StepCtx {k : Nat} (arg : Fin k→Ty) : Fin (k+2)→Ty :=
  Fin.cases Ty.str (prepend arg)

def callH {k : Nat} {arg : Fin k→Ty} (h : Op (k+2) (StepCtx arg) Ty.str) :
    Nat→Env arg→Str→Str :=
  fun y x z=>h.run (extendSort Ty.str z (extend y x))

def actualRec {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Op (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) :
    Op (k+1) (prepend arg) Ty.str :=
  recOp g (callH h) t.op

def truncOp : Op 2 (Fin.cases Ty.str (fun _ : Fin 1=>Ty.num)) Ty.str where
  run x := truncate (x 0) (x 1)
  exponent := 1
  bound x := by
    have hh := truncate_length (x 0) (x 1)
    have hb := budget_coord x 1
    change (show Nat from x 1)≤budget x at hb
    exact hh.trans (by simpa [pow_one,budget] using hb)

def recAt {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Op (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg))
    (a : Term (prepend arg) Ty.num) : Term (prepend arg) Ty.str :=
  .app (actualRec g h t) (replaceIndex a)

def recZero {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Op (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) : Matrix (prepend arg) :=
  .equal (recAt g h t zeroT) (.app g paramTerms)

def recStep {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Op (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) : Matrix (prepend arg) :=
  let old := recAt g h t indexT
  let next : Term (prepend arg) Ty.str := .app h
    (fun j=>Fin.cases (motive:=fun j=>Term (prepend arg) (StepCtx arg j)) old Term.var j)
  let bound : Term (prepend arg) Ty.num := .app t.op Term.var
  .equal (recAt g h t (succT indexT)) (.app truncOp
    (fun j=>by
      refine Fin.cases (motive:=fun j=>Term (prepend arg) (Fin.cases Ty.str (fun _ : Fin 1=>Ty.num) j)) ?_ ?_ j
      · exact next
      · intro i; exact bound))

theorem recZero_std {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Op (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) (x : Env (prepend arg)) :
    satisfies x (recZero g h t) := by
  change (actualRec g h t).run (fun j=>eval x (replaceIndex zeroT j))=g.run (tail x)
  rw [replaceIndex_eval]
  exact eq81 g (callH h) t.op _

theorem recStep_std {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Op (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) (x : Env (prepend arg)) :
    satisfies x (recStep g h t) := by
  change (actualRec g h t).run (fun j=>eval x (replaceIndex (succT indexT) j))=_
  rw [replaceIndex_eval]
  have hh:=eq82 g (callH h) t.op (tail x) (x 0)
  rw [show (eval x (succT indexT) : Nat)= (show Nat from x 0)+1 from rfl]
  refine hh.trans ?_
  change truncate (h.run (extendSort Ty.str ((actualRec g h t).run (extend (x 0) (tail x))) (extend (x 0) (tail x)))) (t.op.run (extend (x 0) (tail x)))=_
  rw [extend_tail]
  congr 1
  apply congrArg h.run
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · change (actualRec g h t).run x=(actualRec g h t).run (fun j=>eval x (replaceIndex indexT j))
    rw [replaceIndex_eval]
    exact (congrArg (actualRec g h t).run (extend_tail x)).symm
  · rfl

theorem recZero_cut {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Op (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg))
    (x : (j : Fin (k+1))→CutCar (prepend arg j)) : csatisfies x (recZero g h t) :=
  universal_transfer _ (recZero_std g h t) x

theorem recStep_cut {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
    (h : Op (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg))
    (x : (j : Fin (k+1))→CutCar (prepend arg j)) : csatisfies x (recStep g h t) :=
  universal_transfer _ (recStep_std g h t) x

#print axioms eval_tsubst
#print axioms eval_msubst
#print axioms replaceIndex_eval
#print axioms A537_std
#print axioms A538_std
#print axioms A537_cut
#print axioms A538_cut
#print axioms recZero_std
#print axioms recStep_std
#print axioms recZero_cut
#print axioms recStep_cut
end
end ATG.GrammarVPVAxiomSchemas
