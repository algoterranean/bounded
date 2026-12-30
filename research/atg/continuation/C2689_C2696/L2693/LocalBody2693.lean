import SchemaPR2685
import ImpParts2685
import Mathlib.Tactic.IntervalCases
namespace ATG.PAResearch.L2693
open PNP.Meta.PA Primrec ATG.PAResearch.L2669 ATG.PAResearch.L2525
open ATG.PAResearch.L2677 (Line checkLine)
open ATG.PAResearch.L2685
set_option maxHeartbeats 4000000

abbrev Frame:=List DFormula×List Nat

def arg (i:Nat) (p:Frame):Nat:=p.2[i]?.getD 0
def fArg (i:Nat) (p:Frame):Option DFormula:=decodeDF (arg i p)
def tArg (i:Nat) (p:Frame):Option PATerm:=decodeTerm (arg i p)
def pArg (i:Nat) (p:Frame):Option DFormula:=p.1[arg i p]?
def impArg (i:Nat) (p:Frame):Option (DFormula×DFormula):=(pArg i p).bind impParts

theorem arg_PR (i:Nat):Primrec (arg i):=
  option_getD.comp (list_getElem?.comp snd (const i)) (const 0)
theorem fArg_PR (i:Nat):Primrec (fArg i):=form_decode_PR.comp (arg_PR i)
theorem tArg_PR (i:Nat):Primrec (tArg i):=term_decode_PR.comp (arg_PR i)
theorem pArg_PR (i:Nat):Primrec (pArg i):=list_getElem?.comp fst (arg_PR i)
theorem impArg_PR (i:Nat):Primrec (impArg i):=option_bind (pArg_PR i) (impParts_PR.comp snd).to₂

-- Exact option-valued schema lifting, with arbitrary typed PR operands.
def map2O {a b c:Type} (f:a→b→c) (x:Option a) (y:Option b):Option c:=
  x.bind fun u=>y.map (f u)
def map3O {a b c d:Type} (f:a×b×c→d) (x:Option a) (y:Option b) (z:Option c):Option d:=
  x.bind fun u=>y.bind fun v=>z.map fun w=>f (u,v,w)
def bind2O {a b c:Type} (f:a→b→Option c) (x:Option a) (y:Option b):Option c:=
  x.bind fun u=>y.bind (f u)

theorem map2O_PR {a b c:Type} [Primcodable a] [Primcodable b] [Primcodable c]
    {f:a→b→c} (hf:Primrec₂ f):Primrec₂ (map2O f):=by
  apply Primrec₂.mk
  exact option_bind fst (to₂ (option_map (snd.comp fst) (to₂ (hf.comp (snd.comp fst) snd))))
theorem bind2O_PR {a b c:Type} [Primcodable a] [Primcodable b] [Primcodable c]
    {f:a→b→Option c} (hf:Primrec₂ f):Primrec₂ (bind2O f):=by
  apply Primrec₂.mk
  exact option_bind fst (to₂ (option_bind (snd.comp fst) (to₂ (hf.comp (snd.comp fst) snd))))
theorem map3O_PR {a b c d:Type} [Primcodable a] [Primcodable b] [Primcodable c] [Primcodable d]
    {f:a×b×c→d} (hf:Primrec f):
    Primrec (fun p:Option a×Option b×Option c=>map3O f p.1 p.2.1 p.2.2):=by
  exact option_bind fst (to₂ (option_bind (fst.comp (snd.comp fst))
    (to₂ (option_map (snd.comp (snd.comp (fst.comp fst)))
      (to₂ (hf.comp (Primrec.pair (snd.comp (fst.comp fst)) (Primrec.pair (snd.comp fst) snd))))))))

def identS (f:DFormula):DFormula:=.imp f f
def kS (f g:DFormula):DFormula:=.imp f (.imp g f)
def sS (p:DFormula×DFormula×DFormula):DFormula:=
  let f:=p.1;let g:=p.2.1;let h:=p.2.2
  .imp (.imp f (.imp g h)) (.imp (.imp f g) (.imp f h))
def dnS (f:DFormula):DFormula:=.imp (.neg (.neg f)) f
def dniS (f:DFormula):DFormula:=.imp f (.neg (.neg f))
def contraS (p:DFormula×DFormula):DFormula:=.imp (.neg p.2) (.neg p.1)
def mpS (p:DFormula×DFormula) (h:DFormula):Option DFormula:=
  if p.1=h then some p.2 else none
def reflS (t:PATerm):DFormula:=.eq t t
def eqSubS (p:DFormula×PATerm×PATerm):DFormula:=
  .imp (.eq p.2.1 p.2.2) (.imp (instAny p.1 p.2.1) (instAny p.1 p.2.2))
def allElimS (f:DFormula) (t:PATerm):DFormula:=.imp (.all f) (instAny f t)
def allDistS (f g:DFormula):DFormula:=.imp (.all (.imp f g)) (.imp (.all f) (.all g))
def allShiftS (f g:DFormula):DFormula:=.imp (.all (.imp (liftFormula f) g)) (.imp f (.all g))
def exIntroS (f:DFormula) (t:PATerm):DFormula:=.imp (instAny f t) (.ex f)
def exDualS (f:DFormula):DFormula:=.imp (.neg (.all (.neg f))) (.ex f)
def exDualRevS (f:DFormula):DFormula:=.imp (.ex f) (.neg (.all (.neg f)))

theorem identS_PR:Primrec identS:=imp_PR.comp Primrec.id Primrec.id
theorem kS_PR:Primrec₂ kS:=(imp_PR.comp fst (imp_PR.comp snd fst)).to₂
theorem sS_PR:Primrec sS:=
  imp_PR.comp (imp_PR.comp fst (imp_PR.comp (fst.comp snd) (snd.comp snd)))
    (imp_PR.comp (imp_PR.comp fst (fst.comp snd)) (imp_PR.comp fst (snd.comp snd)))
theorem dnS_PR:Primrec dnS:=imp_PR.comp (neg_PR.comp neg_PR) Primrec.id
theorem dniS_PR:Primrec dniS:=imp_PR.comp Primrec.id (neg_PR.comp neg_PR)
theorem contraS_PR:Primrec contraS:=imp_PR.comp (neg_PR.comp snd) (neg_PR.comp fst)
theorem mpS_PR:Primrec₂ mpS:=
  (Primrec.ite (Primrec.eq.comp (fst.comp fst) snd)
     (option_some.comp (snd.comp fst)) (const none)).to₂
theorem reflS_PR:Primrec reflS:=eq_PR.comp Primrec.id Primrec.id
theorem eqSubS_PR:Primrec eqSubS:=equalitySub_PR
theorem allElimS_PR:Primrec₂ allElimS:=allElim_PR
theorem allDistS_PR:Primrec₂ allDistS:=
  (imp_PR.comp (all_PR.comp (imp_PR.comp fst snd))
    (imp_PR.comp (all_PR.comp fst) (all_PR.comp snd))).to₂
theorem allShiftS_PR:Primrec₂ allShiftS:=allShift_PR
theorem exIntroS_PR:Primrec₂ exIntroS:=exIntro_PR
theorem exDualS_PR:Primrec exDualS:=
  imp_PR.comp (neg_PR.comp (all_PR.comp neg_PR)) ex_PR
theorem exDualRevS_PR:Primrec exDualRevS:=
  imp_PR.comp ex_PR (neg_PR.comp (all_PR.comp neg_PR))

-- Finite rule bodies; exact list arity checked separately.
def body : Nat→Frame→Option DFormula
  | 0,p=>(fArg 0 p).map identS
  | 1,p=>map2O kS (fArg 0 p) (fArg 1 p)
  | 2,p=>map3O sS (fArg 0 p) (fArg 1 p) (fArg 2 p)
  | 3,p=>(fArg 0 p).map dnS
  | 4,p=>(fArg 0 p).map dniS
  | 5,p=>(impArg 0 p).map contraS
  | 6,p=>bind2O mpS (impArg 0 p) (pArg 1 p)
  | 7,p=>(tArg 0 p).map reflS
  | 8,p=>map3O eqSubS (fArg 0 p) (tArg 1 p) (tArg 2 p)
  | 9,p=>PeanoAxioms[arg 0 p]?
  | 10,p=>(fArg 0 p).map inductionSentence
  | 11,p=>(pArg 0 p).map DFormula.all
  | 12,p=>map2O allElimS (fArg 0 p) (tArg 1 p)
  | 13,p=>map2O allDistS (fArg 0 p) (fArg 1 p)
  | 14,p=>map2O allShiftS (fArg 0 p) (fArg 1 p)
  | 15,p=>map2O exIntroS (fArg 0 p) (tArg 1 p)
  | 16,p=>(fArg 0 p).map exDualS
  | 17,p=>(fArg 0 p).map exDualRevS
  | _,_=>none

theorem body_PR (k:Nat) (hk:k<18):Primrec (body k):=by
  interval_cases k
  · exact (option_map₁ identS_PR).comp (fArg_PR 0)
  · exact (map2O_PR kS_PR).comp (fArg_PR 0) (fArg_PR 1)
  · exact (map3O_PR sS_PR).comp (Primrec.pair (fArg_PR 0) (Primrec.pair (fArg_PR 1) (fArg_PR 2)))
  · exact (option_map₁ dnS_PR).comp (fArg_PR 0)
  · exact (option_map₁ dniS_PR).comp (fArg_PR 0)
  · exact (option_map₁ contraS_PR).comp (impArg_PR 0)
  · exact (bind2O_PR mpS_PR).comp (impArg_PR 0) (pArg_PR 1)
  · exact (option_map₁ reflS_PR).comp (tArg_PR 0)
  · exact (map3O_PR eqSubS_PR).comp (Primrec.pair (fArg_PR 0) (Primrec.pair (tArg_PR 1) (tArg_PR 2)))
  · exact list_getElem?.comp (const PeanoAxioms) (arg_PR 0)
  · exact (option_map₁ inductionSentence_PR).comp (fArg_PR 0)
  · exact (option_map₁ all_PR).comp (pArg_PR 0)
  · exact (map2O_PR allElimS_PR).comp (fArg_PR 0) (tArg_PR 1)
  · exact (map2O_PR allDistS_PR).comp (fArg_PR 0) (fArg_PR 1)
  · exact (map2O_PR allShiftS_PR).comp (fArg_PR 0) (fArg_PR 1)
  · exact (map2O_PR exIntroS_PR).comp (fArg_PR 0) (tArg_PR 1)
  · exact (option_map₁ exDualS_PR).comp (fArg_PR 0)
  · exact (option_map₁ exDualRevS_PR).comp (fArg_PR 0)

#print axioms arg_PR
#print axioms impArg_PR
#print axioms map2O_PR
#print axioms map3O_PR
#print axioms bind2O_PR
#print axioms body_PR
end ATG.PAResearch.L2693
