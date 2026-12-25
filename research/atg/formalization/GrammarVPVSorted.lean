import GrammarNamedBridge

/-! Literal many-sorted universal language with typed operations. No sort
guards, ill-typed values, or unspecified operation interpretations. -/
namespace ATG.GrammarVPVSorted
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.GrammarNamedModel ATG.GrammarNamedSentence ATG.GrammarCut
open Filter
noncomputable section

inductive Ty where | num | str

abbrev Car : Ty → Type
  | .num => Nat
  | .str => {s : List Bool // Canon s}

def size : (s : Ty) → Car s → Nat
  | .num,n => n
  | .str,x => x.val.length

def Seq (s : Ty) := (U : Filter Nat).Product (fun _ : Nat=>Car s)
def seq (s : Ty) (f : Nat → Car s) : Seq s := (f : (U : Filter Nat).Product (fun _ : Nat=>Car s))

def qsize (s : Ty) (x : Seq s) : M :=
  Quotient.liftOn x (fun f=>ofSeq (fun i=>size s (f i)))
    (by intro f g h; exact Quotient.sound (h.mono fun _ hi=>congrArg (size s) hi))

def CutCar (s : Ty) := {x : Seq s // Poly (qsize s x)}

def rep {s : Ty} (x : Seq s) : Nat → Car s := Classical.choose (Quotient.exists_rep x)
theorem rep_eq {s : Ty} (x : Seq s) : seq s (rep x)=x :=
  Classical.choose_spec (Quotient.exists_rep x)

structure Op (k : Nat) (arg : Fin k→Ty) (res : Ty) where
  run : ((j : Fin k)→Car (arg j)) → Car res
  exponent : Nat
  bound : ∀ x, size res (run x) ≤ (2+∑ j,size (arg j) (x j))^exponent

def qapply {k : Nat} {arg : Fin k→Ty} {res : Ty} (f : Op k arg res)
    (x : (j : Fin k) → Seq (arg j)) : Seq res :=
  seq res (fun i=>f.run (fun j=>rep (x j) i))

theorem qapply_seq {k : Nat} {arg : Fin k→Ty} {res : Ty} (f : Op k arg res)
    (x : (j : Fin k) → Nat→Car (arg j)) :
    qapply f (fun j=>seq (arg j) (x j)) = seq res (fun i=>f.run (fun j=>x j i)) := by
  apply Quotient.sound
  have h (j : Fin k) : ∀ᶠ i in (U : Filter Nat), rep (seq (arg j) (x j)) i=x j i :=
    Quotient.exact (rep_eq (seq (arg j) (x j)))
  exact (Filter.eventually_all.mpr h).mono fun i hi => congrArg f.run (funext hi)

theorem qapply_small {k : Nat} {arg : Fin k→Ty} {res : Ty} (f : Op k arg res)
    (x : (j : Fin k) → CutCar (arg j)) :
    Poly (qsize res (qapply f (fun j=>(x j).val))) := by
  have hpoly (j : Fin k) : Poly (ofSeq fun i=>size (arg j) (rep (x j).val i)) := by
    change Poly (qsize (arg j) (seq (arg j) (rep (x j).val)))
    rw [rep_eq]
    exact (x j).property
  have hs := poly_fin_sum (fun j i=>size (arg j) (rep (x j).val i)) hpoly
  have hb := poly_add_seq (fun _=>2) _ (std_poly 2) hs
  have hp := poly_power _ hb f.exponent
  change Poly (ofSeq fun i=>size res (f.run (fun j=>rep (x j).val i)))
  exact poly_initial hp ((leM_seq _ _).mpr (Filter.Eventually.of_forall fun i=>f.bound _))

def capply {k : Nat} {arg : Fin k→Ty} {res : Ty} (f : Op k arg res)
    (x : (j : Fin k)→CutCar (arg j)) : CutCar res :=
  ⟨qapply f (fun j=>(x j).val),qapply_small f x⟩

inductive Term {n : Nat} (ctx : Fin n→Ty) : Ty → Type
  | var (j : Fin n) : Term ctx (ctx j)
  | app {k : Nat} {arg : Fin k→Ty} {res : Ty} (f : Op k arg res)
      (ts : (j : Fin k)→Term ctx (arg j)) : Term ctx res

def eval {n : Nat} {ctx : Fin n→Ty} (x : (j : Fin n)→Car (ctx j)) :
    {s : Ty}→Term ctx s→Car s
  | _,.var j => x j
  | _,.app f ts => f.run (fun j=>eval x (ts j))

def ceval {n : Nat} {ctx : Fin n→Ty} (x : (j : Fin n)→CutCar (ctx j)) :
    {s : Ty}→Term ctx s→CutCar s
  | _,.var j => x j
  | _,.app f ts => capply f (fun j=>ceval x (ts j))

theorem ceval_seq {n : Nat} {ctx : Fin n→Ty} {s : Ty}
    (t : Term ctx s) (x : (j : Fin n)→CutCar (ctx j))
    (r : (j : Fin n)→Nat→Car (ctx j))
    (hr : ∀ j,seq (ctx j) (r j)=(x j).val) :
    (ceval x t).val=seq s (fun i=>eval (fun j=>r j i) t) := by
  induction t with
  | var j => exact (hr j).symm
  | app f ts ih =>
    simp only [ceval,capply,eval]
    rw [show (fun j=>(ceval x (ts j)).val) =
         (fun j=>seq _ (fun i=>eval (fun j=>r j i) (ts j))) from funext ih]
    exact qapply_seq _ _

/-- Open matrices are literal formulas of the sorted FP language, with
ordinary relations represented by their Boolean characteristic operations. -/
inductive Matrix {n : Nat} (ctx : Fin n→Ty) : Type
  | falsum : Matrix ctx
  | equal {s : Ty} (a b : Term ctx s) : Matrix ctx
  | impl (a b : Matrix ctx) : Matrix ctx

def satisfies {n : Nat} {ctx : Fin n→Ty} (x : (j : Fin n)→Car (ctx j)) :
    Matrix ctx→Prop
  | .falsum => False
  | .equal a b => eval x a=eval x b
  | .impl a b => satisfies x a→satisfies x b

def csatisfies {n : Nat} {ctx : Fin n→Ty} (x : (j : Fin n)→CutCar (ctx j)) :
    Matrix ctx→Prop
  | .falsum => False
  | .equal a b => ceval x a=ceval x b
  | .impl a b => csatisfies x a→csatisfies x b

theorem matrix_los {n : Nat} {ctx : Fin n→Ty} (p : Matrix ctx)
    (x : (j : Fin n)→CutCar (ctx j)) (r : (j : Fin n)→Nat→Car (ctx j))
    (hr : ∀ j, seq (ctx j) (r j)=(x j).val) :
    csatisfies x p ↔ ∀ᶠ i in (U : Filter Nat),satisfies (fun j=>r j i) p := by
  induction p with
  | falsum => exact (Filter.eventually_const).symm
  | equal a b =>
    change ceval x a=ceval x b ↔ _
    rw [← Subtype.val_inj,ceval_seq a x r hr,ceval_seq b x r hr]
    constructor
    · intro h; exact Quotient.exact h
    · intro h; apply Quotient.sound; exact h
  | impl a b ha hb =>
    simp only [csatisfies,satisfies,ha,hb]
    exact Ultrafilter.eventually_imp.symm

/-- Full typed universal-axiom transfer, for every finite arity and every
actual matrix containing arbitrarily many sorted bounded operations. -/
theorem universal_transfer {n : Nat} {ctx : Fin n→Ty} (p : Matrix ctx)
    (h : ∀ x,satisfies x p) : ∀ x,csatisfies x p := by
  intro x
  apply (matrix_los p x (fun j=>rep (x j).val) (fun j=>rep_eq _)).mpr
  exact Filter.Eventually.of_forall fun _=>h _

#print axioms rep_eq
#print axioms qapply_seq
#print axioms qapply_small
#print axioms ceval_seq
#print axioms matrix_los
#print axioms universal_transfer
end
end ATG.GrammarVPVSorted
