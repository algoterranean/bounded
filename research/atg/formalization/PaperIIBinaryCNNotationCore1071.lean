import PaperIIBinaryCNNotation1071

namespace ATG.PaperII.BinaryCNNotationCore1071
open ATG.PaperII.BinaryCNShift1071 ATG.PaperII.BinaryCNCompare1071 ATG.PaperII.BinaryCNTerm1071
open ATG.PaperII.BinaryCNGates1071 ATG.PaperII.BinaryCNBase1071 ATG.PaperII.BinaryCNNotation1071
open ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation
open ATG.GrammarVPVFormedPower ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas
open ATG.GrammarVPVCodedSubstitution ATG.GrammarVPVBase
open ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 1800000

abbrev C (n:Nat) := Code n (SS n) .str
def baseT {n:Nat}(g:C n)(b:C (n+1)):CTerm (n+1) (SS (n+1)) .str :=
  capT (.app g (fun j=>.var j.succ)) (.app b (fun j=>Fin.cases (.app ATG.PaperII.BinaryCNPrimitives1071.zeroCode (fun j=>Fin.elim0 j)) (fun i=>.var i.succ) j))

abbrev SC (n:Nat) := StepCtx (SS (n+1))
def yT {n:Nat}:CTerm (n+3) (SC n) .str := .var 2
def pastT {n:Nat}:CTerm (n+3) (SC n) .str := prefixT yT (.var 1)
def nextT {n:Nat}:CTerm (n+3) (SC n) .str := prefixT yT (cplus (.var 1) oT)
def xT {n:Nat}(j:Fin n):CTerm (n+3) (SC n) .str := .var j.succ.succ.succ
def hT {n:Nat}(h:C (n+2)):CTerm (n+3) (SC n) .str :=
  .app h (Fin.cases (.var 0) (Fin.cases pastT xT))
def bT {n:Nat}(b:C (n+1)):CTerm (n+3) (SC n) .str :=
  .app b (Fin.cases nextT xT)
def stepT {n:Nat}(h0 h1:C (n+2))(b:C (n+1)):CTerm (n+3) (SC n) .str :=
  capT (chooseT nextT (hT h0) (hT h1)) (bT b)

def capBound {n:Nat}(b:C (n+1)):Base (prepend (SS (n+1))) :=
  bpow (.add (.add .one .one) (bsum (fun (j:Fin (n+1))=>.sizeVar j.succ))) (realizeCode b).exponent

def loop {n:Nat}(g:C n)(h0 h1:C (n+2))(b:C (n+1)):Code (n+2) (prepend (SS (n+1))) .str :=
  .recursion (wrap (baseT g b)) (wrap (stepT h0 h1 b)) (capBound b)
def notationCode {n:Nat}(g:C n)(h0 h1:C (n+2))(b:C (n+1)):C (n+1) :=
  wrap (.app (loop g h0 h1 b) (Fin.cases (motive:=fun j=>CTerm (n+1) (SS (n+1)) (prepend (SS (n+1)) j))
    (clen (.var 0)) CTerm.var))

theorem base_exact {n:Nat}(G:ATG.BinaryPVFormation.Code n)(B:ATG.BinaryPVFormation.Code (n+1))
    (g:C n)(b:C (n+1))(hg:Rep G g)(hb:Rep B b)(y:Nat)(x:ATG.BinaryPVFormation.Args n):
    eval (args (ATG.BinaryPVFormation.push y x)) (realizeTerm (baseT g b))=
      str (ATG.BinaryPVFormation.capValue (ATG.BinaryPVFormation.evalCode G x)
        (ATG.BinaryPVFormation.evalCode B (ATG.BinaryPVFormation.push 0 x))) := by
  apply capT_exact
  · apply Subtype.ext
    exact hg x
  · apply Subtype.ext
    have he : (fun j=>eval (args (ATG.BinaryPVFormation.push y x))
        (realizeTerm (Fin.cases (.app ATG.PaperII.BinaryCNPrimitives1071.zeroCode (fun j=>Fin.elim0 j)) (fun i=>.var i.succ) j))) =
          args (ATG.BinaryPVFormation.push 0 x) := by
      funext j
      cases j using Fin.cases with
      | zero=>apply Subtype.ext; exact ATG.PaperII.BinaryCNPrimitives1071.zero_rep Fin.elim0
      | succ j=>rfl
    change ((realizeCode b).run _).val=_
    rw [he]
    exact hb _

abbrev bp := @ATG.BinaryPVFormation.push
abbrev ev := @ATG.BinaryPVFormation.evalCode
def stepEnv {n:Nat}(y j z:Nat)(x:ATG.BinaryPVFormation.Args n):Env (SC n) :=
  extendSort Ty.str (str z) (extend j (args (bp y x)))

theorem h_exact {n:Nat}(H:ATG.BinaryPVFormation.Code (n+2))(h:C (n+2))(hh:Rep H h)
    (y j z:Nat)(x:ATG.BinaryPVFormation.Args n):
    eval (stepEnv y j z x) (realizeTerm (hT h))=str (ev H (bp z (bp (pre y j) x))) := by
  apply Subtype.ext
  have he : (fun l=>eval (stepEnv y j z x) (realizeTerm ((Fin.cases (motive:=fun _=>CTerm (n+3) (SC n) .str) (.var 0) (Fin.cases (motive:=fun _=>CTerm (n+3) (SC n) .str) pastT xT)) l)))=
      args (bp z (bp (pre y j) x)) := by
    funext l
    cases l using Fin.cases with
    | zero=>rfl
    | succ l=>
      cases l using Fin.cases with
      | zero=>exact prefixT_exact (stepEnv y j z x) yT (.var 1) y j rfl rfl
      | succ l=>rfl
  change ((realizeCode h).run _).val=_
  rw [he]
  exact hh _

theorem b_exact {n:Nat}(B:ATG.BinaryPVFormation.Code (n+1))(b:C (n+1))(hb:Rep B b)
    (y j z:Nat)(x:ATG.BinaryPVFormation.Args n):
    eval (stepEnv y j z x) (realizeTerm (bT b))=str (ev B (bp (pre y (j+1)) x)) := by
  apply Subtype.ext
  have he : (fun l=>eval (stepEnv y j z x) (realizeTerm (Fin.cases nextT xT l)))=
      args (bp (pre y (j+1)) x) := by
    funext l
    cases l using Fin.cases with
    | zero=>exact prefixT_exact _ _ _ y (j+1) rfl rfl
    | succ l=>rfl
  change ((realizeCode b).run _).val=_
  rw [he]
  exact hb _

theorem step_exact {n:Nat}(H0 H1:ATG.BinaryPVFormation.Code (n+2))(B:ATG.BinaryPVFormation.Code (n+1))
    (h0 h1:C (n+2))(b:C (n+1))(h0r:Rep H0 h0)(h1r:Rep H1 h1)(br:Rep B b)
    (y j z:Nat)(x:ATG.BinaryPVFormation.Args n):
    eval (stepEnv y j z x) (realizeTerm (stepT h0 h1 b))=
      str (ATG.BinaryPVFormation.capValue
        ((if pre y (j+1)%2=0 then ev H0 else ev H1) (bp z (bp (pre y j) x)))
        (ev B (bp (pre y (j+1)) x))) := by
  have hchoose := chooseT_exact (stepEnv y j z x) nextT (hT h0) (hT h1)
    (pre y (j+1)) (ev H0 (bp z (bp (pre y j) x))) (ev H1 (bp z (bp (pre y j) x)))
    (prefixT_exact _ _ _ y (j+1) rfl rfl)
    (h_exact _ _ h0r _ _ _ _) (h_exact _ _ h1r _ _ _ _)
  have hcap := capT_exact (stepEnv y j z x) (chooseT nextT (hT h0) (hT h1)) (bT b) _ _
    hchoose (b_exact _ _ br _ _ _ _)
  rw [show (if pre y (j+1)%2=1 then ev H1 (bp z (bp (pre y j) x)) else ev H0 (bp z (bp (pre y j) x)))=
      (if pre y (j+1)%2=0 then ev H0 else ev H1) (bp z (bp (pre y j) x)) from by
        split <;> split <;> simp_all] at hcap
  exact hcap

#print axioms h_exact
#print axioms b_exact
#print axioms step_exact
#print axioms base_exact
end
end ATG.PaperII.BinaryCNNotationCore1071
