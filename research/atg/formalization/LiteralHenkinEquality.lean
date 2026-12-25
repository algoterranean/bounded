import LiteralHenkinUniversal

namespace ATG.TwoSorted
open FullFormula
namespace HenkinState
variable {T : Theory} (S : HenkinState T)

def nEq (a b : NTerm) : Prop := S.has (eqN a b)
def sEq (i j : Nat) : Prop := S.has (eqS i j)

theorem nRefl (a : NTerm) : S.nEq a a := S.from0 (.eqNI a)
theorem sRefl (i : Nat) : S.sEq i i := S.from0 (.eqSI i)

theorem nReplace (a b : NTerm) (p : FullFormula) (hab : S.nEq a b)
    (hp : S.has (instN p a)) : S.has (instN p b) :=
  S.from2 hab hp (.eqNE (a:=a) (b:=b) p (.hyp (by simp)) (.hyp (by simp)))

theorem sReplace (i j : Nat) (p : FullFormula) (hij : S.sEq i j)
    (hp : S.has (instS p i)) : S.has (instS p j) :=
  S.from2 hij hp (.eqSE (i:=i) (j:=j) p (.hyp (by simp)) (.hyp (by simp)))

def NL (t : NTerm) := renameTerm Nat.succ id t
def SL (t : NTerm) := renameTerm id Nat.succ t

theorem nSymm {a b : NTerm} (h : S.nEq a b) : S.nEq b a := by
  have hp : S.has (instN (eqN (.var 0) (NL a)) a) := by
    simpa [instN,subst,subBound,eqN,subTerm,push,NL,undo_liftTermN] using S.nRefl a
  simpa [instN,subst,subBound,eqN,subTerm,push,NL,undo_liftTermN] using S.nReplace a b _ h hp

theorem nTrans {a b c : NTerm} (h : S.nEq a b) (h' : S.nEq b c) : S.nEq a c := by
  have hp : S.has (instN (eqN (NL a) (.var 0)) b) := by
    simpa [instN,subst,subBound,eqN,subTerm,push,NL,undo_liftTermN] using h
  simpa [instN,subst,subBound,eqN,subTerm,push,NL,undo_liftTermN] using S.nReplace b c _ h' hp

theorem sSymm {i j : Nat} (h : S.sEq i j) : S.sEq j i := by
  have hp : S.has (instS (eqS 0 (i+1)) i) := by simpa [instS,subst,subBound,eqS,push,id] using S.sRefl i
  simpa [instS,subst,subBound,eqS,push,id] using S.sReplace i j _ h hp

theorem sTrans {i j k : Nat} (h : S.sEq i j) (h' : S.sEq j k) : S.sEq i k := by
  have hp : S.has (instS (eqS (i+1) 0) j) := by simpa [instS,subst,subBound,eqS,push,id] using h
  simpa [instS,subst,subBound,eqS,push,id] using S.sReplace j k _ h' hp

theorem addCongr {a b c d : NTerm} (ha : S.nEq a b) (hc : S.nEq c d) :
    S.nEq (.add a c) (.add b d) := by
  have hp : S.has (instN (eqN (NL (.add a c)) (.add (.var 0) (NL c))) a) := by
    simpa [instN,subst,subBound,eqN,subTerm,push,NL,undo_liftTermN] using S.nRefl (.add a c)
  have h1 : S.nEq (.add a c) (.add b c) := by
    simpa [instN,subst,subBound,eqN,subTerm,push,NL,undo_liftTermN] using S.nReplace a b _ ha hp
  have hp' : S.has (instN (eqN (NL (.add a c)) (.add (NL b) (.var 0))) c) := by
    simpa [instN,subst,subBound,eqN,subTerm,push,NL,undo_liftTermN] using h1
  simpa [instN,subst,subBound,eqN,subTerm,push,NL,undo_liftTermN] using S.nReplace c d _ hc hp'

theorem mulCongr {a b c d : NTerm} (ha : S.nEq a b) (hc : S.nEq c d) :
    S.nEq (.mul a c) (.mul b d) := by
  have hp : S.has (instN (eqN (NL (.mul a c)) (.mul (.var 0) (NL c))) a) := by
    simpa [instN,subst,subBound,eqN,subTerm,push,NL,undo_liftTermN] using S.nRefl (.mul a c)
  have h1 : S.nEq (.mul a c) (.mul b c) := by
    simpa [instN,subst,subBound,eqN,subTerm,push,NL,undo_liftTermN] using S.nReplace a b _ ha hp
  have hp' : S.has (instN (eqN (NL (.mul a c)) (.mul (NL b) (.var 0))) c) := by
    simpa [instN,subst,subBound,eqN,subTerm,push,NL,undo_liftTermN] using h1
  simpa [instN,subst,subBound,eqN,subTerm,push,NL,undo_liftTermN] using S.nReplace c d _ hc hp'

theorem lengthCongr {i j : Nat} (h : S.sEq i j) : S.nEq (.length i) (.length j) := by
  have hp : S.has (instS (eqN (.length (i+1)) (.length 0)) i) := by
    simpa [instS,subst,subBound,subTerm,eqN,push,id] using S.nRefl (.length i)
  simpa [instS,subst,subBound,subTerm,eqN,push,id] using S.sReplace i j _ h hp

def leAt (a b : NTerm) : FullFormula := .bounded (.le a b)
def bitAt (a : NTerm) (i : Nat) : FullFormula := .bounded (.bit a i)

theorem leTransport {a b c d : NTerm} (ha:S.nEq a b) (hc:S.nEq c d) (h:S.has (leAt a c)) :
    S.has (leAt b d) := by
  have hp : S.has (instN (leAt (.var 0) (NL c)) a) := by
    simpa [instN,subst,subBound,leAt,subTerm,push,NL,undo_liftTermN] using h
  have h1 : S.has (leAt b c) := by
    simpa [instN,subst,subBound,leAt,subTerm,push,NL,undo_liftTermN] using S.nReplace a b _ ha hp
  have hp' : S.has (instN (leAt (NL b) (.var 0)) c) := by
    simpa [instN,subst,subBound,leAt,subTerm,push,NL,undo_liftTermN] using h1
  simpa [instN,subst,subBound,leAt,subTerm,push,NL,undo_liftTermN] using S.nReplace c d _ hc hp'

theorem bitTransport {a b : NTerm} {i j : Nat} (ha:S.nEq a b) (hc:S.sEq i j) (h:S.has (bitAt a i)) :
    S.has (bitAt b j) := by
  have hp : S.has (instN (bitAt (.var 0) i) a) := by
    simpa [instN,subst,subBound,bitAt,subTerm,push,id] using h
  have h1 : S.has (bitAt b i) := by
    simpa [instN,subst,subBound,bitAt,subTerm,push,id] using S.nReplace a b _ ha hp
  have hp' : S.has (instS (bitAt (SL b) 0) i) := by
    simpa [instS,subst,subBound,bitAt,subTerm,push,SL,undo_liftTermS] using h1
  simpa [instS,subst,subBound,bitAt,subTerm,push,SL,undo_liftTermS] using S.sReplace i j _ hc hp'

def numSetoid : Setoid NTerm where
  r:=S.nEq
  iseqv:=⟨S.nRefl,@S.nSymm,@S.nTrans⟩
def strSetoid : Setoid Nat where
  r:=S.sEq
  iseqv:=⟨S.sRefl,@S.sSymm,@S.sTrans⟩

end HenkinState
end ATG.TwoSorted
#print axioms ATG.TwoSorted.HenkinState.numSetoid
#print axioms ATG.TwoSorted.HenkinState.strSetoid
#print axioms ATG.TwoSorted.HenkinState.addCongr
#print axioms ATG.TwoSorted.HenkinState.mulCongr
#print axioms ATG.TwoSorted.HenkinState.lengthCongr
#print axioms ATG.TwoSorted.HenkinState.leTransport
#print axioms ATG.TwoSorted.HenkinState.bitTransport
