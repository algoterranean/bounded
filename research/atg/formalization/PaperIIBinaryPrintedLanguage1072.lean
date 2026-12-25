import PaperIIBinaryPrintedOrder1072

/-! Explicit finite symbol and term translation for the unrenumbered
printed presentation. The translation is structural; it never selects a
merely standard-equivalent function symbol. -/
namespace ATG.PaperII.BinaryPrintedLanguage1072
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms
open ATG.PaperII.BinaryPrintedOrder1072
noncomputable section

mutual
inductive PCode : Nat→Type where
  | zero : PCode 0
  | succ : PCode 1
  | add : PCode 2
  | mul : PCode 2
  | len : PCode 1
  | msp : PCode 2
  | smash : PCode 2
  | compose {n:Nat}:PTerm n→PCode n
  | notation {n:Nat}:PCode n→PCode (n+2)→PCode (n+2)→PCode (n+1)→PCode (n+1)
inductive PTerm : Nat→Type where
  | var {n:Nat}:Fin n→PTerm n
  | app {m n:Nat}:PCode n→(Fin n→PTerm m)→PTerm m
end

mutual
def translateCode : {n:Nat}→PCode n→Code n
  | _,.zero=>.zero
  | _,.succ=>.succ
  | _,.add=>.add
  | _,.mul=>.mul
  | _,.len=>.len
  | _,.msp=>.msp
  | _,.smash=>.smash
  | _,.compose t=>.compose (translateTerm t)
  | _,.notation g h0 h1 b=>printRec (translateCode g) (translateCode h0) (translateCode h1) (translateCode b)
def translateTerm : {n:Nat}→PTerm n→Term n
  | _,.var j=>.var j
  | _,.app f t=>.app (translateCode f) (fun j=>translateTerm (t j))
end

def interp (M:Structure){n:Nat}(f:PCode n)(x:Env M n):M.Carrier:=M.func (translateCode f) x

def pValue (M:Structure):{n:Nat}→PTerm n→Env M n→M.Carrier
  | _,.var j,x=>x j
  | _,.app f ts,x=>interp M f (fun j=>pValue M (ts j) x)

theorem term_exact (M:Structure):{n:Nat}→(t:PTerm n)→(x:Env M n)→pValue M t x=value M (translateTerm t) x
  | _,.var j,x=>rfl
  | _,.app f ts,x=>by
    change M.func (translateCode f) _=M.func (translateCode f) _
    congr 1
    funext j
    exact term_exact M (ts j) x

theorem compose_exact (M:Structure)(ha:AxTruth M){n:Nat}(t:PTerm n)(x:Env M n):
    interp M (.compose t) x=pValue M t x:=by
  rw [term_exact]
  exact comp_eq M ha _ _

theorem notation_exact (M:Structure)(ha:AxTruth M){n:Nat}(g:PCode n)(h0 h1:PCode (n+2))(b:PCode (n+1))
    (x:Env M n)(y:M.Carrier):
    let f:=PCode.notation g h0 h1 b
    let fv:=interp M f (Fin.snoc x y)
    let hv0:=interp M h0 (Fin.snoc (Fin.snoc x y) fv)
    let hv1:=interp M h1 (Fin.snoc (Fin.snoc x y) fv)
    M.le fv (interp M b (Fin.snoc x y)) ∧
    (M.le (interp M g x) (interp M b (Fin.snoc x (mz M)))→
      interp M f (Fin.snoc x (mz M))=interp M g x) ∧
    (y≠mz M ∧ M.le hv0 (interp M b (Fin.snoc x (m2 M y)))→
      interp M f (Fin.snoc x (m2 M y))=hv0) ∧
    (M.le hv1 (interp M b (Fin.snoc x (mS M (m2 M y))))→
      interp M f (Fin.snoc x (mS M (m2 M y)))=hv1):=
  printed_guards M ha (translateCode g) (translateCode h0) (translateCode h1) (translateCode b) x y

inductive PForm : Nat→Type where
  | falsum {n:Nat}:PForm n
  | eq {n:Nat}:PTerm n→PTerm n→PForm n
  | le {n:Nat}:PTerm n→PTerm n→PForm n
  | imp {n:Nat}:PForm n→PForm n→PForm n
  | and {n:Nat}:PForm n→PForm n→PForm n
  | or {n:Nat}:PForm n→PForm n→PForm n
  | not {n:Nat}:PForm n→PForm n
  | all {n:Nat}:PForm (n+1)→PForm n
  | some {n:Nat}:PForm (n+1)→PForm n

def translateForm : {n:Nat}→PForm n→Form n
  | _,.falsum=>.falsum
  | _,.eq a b=>.eq (translateTerm a) (translateTerm b)
  | _,.le a b=>.le (translateTerm a) (translateTerm b)
  | _,.imp p q=>.imp (translateForm p) (translateForm q)
  | _,.and p q=>.and (translateForm p) (translateForm q)
  | _,.or p q=>.or (translateForm p) (translateForm q)
  | _,.not p=>.not (translateForm p)
  | _,.all p=>.all (translateForm p)
  | _,.some p=>.some (translateForm p)

def pHolds (M:Structure):{n:Nat}→Env M n→PForm n→Prop
  | _,_,.falsum=>False
  | _,x,.eq a b=>pValue M a x=pValue M b x
  | _,x,.le a b=>M.le (pValue M a x) (pValue M b x)
  | _,x,.imp p q=>pHolds M x p→pHolds M x q
  | _,x,.and p q=>pHolds M x p∧pHolds M x q
  | _,x,.or p q=>pHolds M x p∨pHolds M x q
  | _,x,.not p=>¬pHolds M x p
  | _,x,.all p=>∀ y,pHolds M (extend y x) p
  | _,x,.some p=>∃ y,pHolds M (extend y x) p

theorem form_exact (M:Structure){n:Nat}(p:PForm n)(x:Env M n):
    pHolds M x p↔Holds M x (translateForm p):=by
  induction p with
  | falsum=>rfl
  | eq a b | le a b=>simp only [pHolds,translateForm,Holds,term_exact]
  | imp p q hp hq | and p q hp hq | or p q hp hq=>simp only [pHolds,translateForm,Holds,hp,hq]
  | not p hp=>simp only [pHolds,translateForm,Holds,hp]
  | all p hp | some p hp=>simp only [pHolds,translateForm,Holds,hp]

#print axioms term_exact
#print axioms compose_exact
#print axioms notation_exact
#print axioms form_exact
end
end ATG.PaperII.BinaryPrintedLanguage1072
