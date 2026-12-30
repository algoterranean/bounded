import PropositionalGap2701
import Dispatcher2693
namespace ATG.PAResearch.L2701
open PNP.Meta.PA Primrec
open ATG.PAResearch.L2693 ATG.PAResearch.L2685
open ATG.PAResearch.L2677 (Line checkLine)
open ATG.PAResearch.L2517
open Arithmetic (feval)

theorem literalClassicalC_PR:Primrec₂ literalClassicalC:=
  (imp_PR.comp (imp_PR.comp (neg_PR.comp snd) (neg_PR.comp fst)) (imp_PR.comp fst snd)).to₂

-- Implement the extra exact schema as tag 18 and preserve 0..17.
-- This is a separate checker; do not silently relabel prior ProofD as
-- the extended checker.
def classicalBody (p:Frame):Option DFormula:=
  if p.2.length=2 then map2O literalClassicalC (fArg 0 p) (fArg 1 p) else none
theorem classicalBody_PR:Primrec classicalBody:=
  Primrec.ite (Primrec.eq.comp (list_length.comp snd) (const 2))
    ((map2O_PR literalClassicalC_PR).comp (fArg_PR 0) (fArg_PR 1)) (const none)

def checkLinePlus (prev:List DFormula) (l:Line):Option DFormula:=
  if l.1=18 then classicalBody (prev,l.2) else checkLine prev l
theorem checkLinePlus_PR:Primrec₂ checkLinePlus:=
  (Primrec.ite (Primrec.eq.comp (fst.comp snd) (const 18))
    (classicalBody_PR.comp (Primrec.pair fst (snd.comp snd)))
    (checkLine_PR.comp fst snd)).to₂

theorem classicalLine_exact (prev:List DFormula) (f g:DFormula):
    checkLinePlus prev (18,[gnumDF f,gnumDF g])=some (literalClassicalC f g):=by
  simp [checkLinePlus,classicalBody,fArg,arg,map2O,decodeDF_gnumDF]

theorem checkLinePlus_old (prev:List DFormula) (l:Line) (h:l.1≠18):
    checkLinePlus prev l=checkLine prev l:=by simp [checkLinePlus,h]

theorem classicalBody_sound (A:Arithmetic) (ρ:A.Env) (p:Frame) (f:DFormula)
    (h:classicalBody p=some f):feval A ρ f:=by
  unfold classicalBody at h
  split at h
  · unfold map2O at h
    cases ha:fArg 0 p <;> cases hb:fArg 1 p <;> simp [ha,hb] at h
    subst f
    exact literalClassicalC_valid A ρ _ _
  · contradiction

#print axioms checkLinePlus_PR
#print axioms classicalLine_exact
#print axioms checkLinePlus_old
#print axioms classicalBody_sound
end ATG.PAResearch.L2701
