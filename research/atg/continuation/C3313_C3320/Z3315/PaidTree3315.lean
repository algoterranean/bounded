import PlusNumeric2701
namespace Z3315
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2669 ATG.PAResearch.L2677 ATG.PAResearch.L2701
inductive Step where
  | ident (f : DFormula) | k (f g : DFormula) | s (f g h : DFormula)
  | dn (f : DFormula) | dn_intro (f : DFormula) | contra (i : Nat)
  | mp (i j : Nat) | refl (t : PATerm) | eq_sub (f : DFormula) (s t : PATerm)
  | peano (i : Nat) | induction (f : DFormula) | all_intro (i : Nat)
  | all_elim (f : DFormula) (t : PATerm) | all_distrib (f g : DFormula)
  | all_shift (f g : DFormula) | ex_intro (f : DFormula) (t : PATerm)
  | ex_dual (f : DFormula) | ex_dual_rev (f : DFormula) | classicalC (f g : DFormula)
def encode : Step → Line
  | .ident f => (0,[gnumDF f])
  | .k f g => (1,[gnumDF f,gnumDF g])
  | .s f g h => (2,[gnumDF f,gnumDF g,gnumDF h])
  | .dn f => (3,[gnumDF f])
  | .dn_intro f => (4,[gnumDF f])
  | .contra i => (5,[i])
  | .mp i j => (6,[i,j])
  | .refl t => (7,[gnumTerm t])
  | .eq_sub f s t => (8,[gnumDF f,gnumTerm s,gnumTerm t])
  | .peano i => (9,[i])
  | .induction f => (10,[gnumDF f])
  | .all_intro i => (11,[i])
  | .all_elim f t => (12,[gnumDF f,gnumTerm t])
  | .all_distrib f g => (13,[gnumDF f,gnumDF g])
  | .all_shift f g => (14,[gnumDF f,gnumDF g])
  | .ex_intro f t => (15,[gnumDF f,gnumTerm t])
  | .ex_dual f => (16,[gnumDF f])
  | .ex_dual_rev f => (17,[gnumDF f])
  | .classicalC f g => (18,[gnumDF f,gnumDF g])
def direct (prev : List DFormula) : Step → Option DFormula
  | .ident f => some (.imp f f)
  | .k f g => some (.imp f (.imp g f))
  | .s f g h => some (.imp (.imp f (.imp g h)) (.imp (.imp f g) (.imp f h)))
  | .dn f => some (.imp (.neg (.neg f)) f)
  | .dn_intro f => some (.imp f (.neg (.neg f)))
  | .contra i => match prev[i]? with | some (.imp f g) => some (.imp (.neg g) (.neg f)) | _ => none
  | .mp i j => match prev[i]?,prev[j]? with | some (.imp f g),some h => if f=h then some g else none | _,_=>none
  | .refl t => some (.eq t t)
  | .eq_sub f s t => some (.imp (.eq s t) (.imp (instAny f s) (instAny f t)))
  | .peano i => PeanoAxioms[i]?
  | .induction f => some (inductionSentence f)
  | .all_intro i => (prev[i]?).map DFormula.all
  | .all_elim f t => some (.imp (.all f) (instAny f t))
  | .all_distrib f g => some (.imp (.all (.imp f g)) (.imp (.all f) (.all g)))
  | .all_shift f g => some (.imp (.all (.imp (liftFormula f) g)) (.imp f (.all g)))
  | .ex_intro f t => some (.imp (instAny f t) (.ex f))
  | .ex_dual f => some (.imp (.neg (.all (.neg f))) (.ex f))
  | .ex_dual_rev f => some (.imp (.ex f) (.neg (.all (.neg f))))
  | .classicalC f g => some (literalClassicalC f g)
theorem direct_exact (prev : List DFormula) (s : Step) :
    checkLinePlus prev (encode s) = direct prev s := by
  cases s <;> simp [checkLinePlus,encode,direct,checkLine,decodeDF_gnumDF,decodeTerm_gnumTerm,classicalLine_exact]
  all_goals try rfl
  case all_intro i => cases h:prev[i]? <;> simp [h]
  case classicalC f g => simpa [checkLinePlus] using classicalLine_exact prev f g
def directRun (prev : List DFormula) : List Step → Option (List DFormula)
  | [] => some prev
  | s::ss => do
    let f ← direct prev s
    directRun (f::prev) ss

def encodedRun (prev : List DFormula) : List Line → Option (List DFormula)
  | [] => some prev
  | s::ss => do
    let f ← checkLinePlus prev s
    encodedRun (f::prev) ss

theorem receipt_exact (prev : List DFormula) (ss : List Step) :
    encodedRun prev (ss.map encode) = directRun prev ss := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons,encodedRun,directRun,direct_exact]
    cases h:direct prev s <;> simp [h,ih]

#print axioms direct_exact
#print axioms receipt_exact
end Z3315
