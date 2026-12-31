import Quantifier3510
import LengthModel3446
import Arithmetic3510
import PaperIICanonicalClockFormed
import BinaryPVCNCompiler

namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVCut ATG.BinaryPVIteration
open ATG.BinaryPVCNCompiler ATG.BinaryPVSortedRep ATG.BinaryPVCompare
open ATG.GrammarVPVSorted
open ATG.PaperII.CanonicalClockFormed (clockCode clockCode_exact arg)
noncomputable section
set_option maxHeartbeats 4000000

theorem msp_size_exact (a k:Nat):(msp a k).size=a.size-k:=by
  induction k with
  | zero=>simp [msp]
  | succ k ih=>
    rw [msp_next]
    by_cases h:msp a k=0
    · rw [h];simp [Nat.size_zero]
      have hh:a.size-k=0:=by rw [h,Nat.size_zero] at ih;exact ih.symm
      omega
    · have hs:=size_half (msp a k) h
      change (msp a k).size=((msp a k)/2).size+1 at hs
      omega

-- Returns a represented old number of length i when i≤|w|;
-- for any input, its length is min(i,|w|). Actual formed monus.
def shortCarrier {n:Nat}(w i:Term n):Term n:=
  ms w (subTerm (len w) i)

theorem shortCarrier_exact {n:Nat}(w i:Term n)(x:Args n):
    (evalTerm (shortCarrier w i) x).size=min (evalTerm i x) (evalTerm w x).size:=by
  change (evalCode .msp (fun j=>evalTerm (![w,subTerm (len w) i] j) x)).size=_
  rw [eval_vec2]
  change (msp (evalTerm w x) (evalTerm (subTerm (len w) i) x)).size=_
  rw [msp_size_exact,subTerm_exact]
  change (evalTerm w x).size-((evalTerm w x).size-evalTerm i x)=_
  omega

theorem UOpen_smallFacts {P:Structure}(HU:UOpen P):SmallFacts P:=by
  have hz:value P (z:Term 0) Fin.elim0=smallZero P:=by
    change P.func .zero (fun j=>value P (Fin.elim0 j) Fin.elim0)=smallZero P
    have he:(fun j=>value P (Fin.elim0 j) Fin.elim0)=(Fin.elim0:Fin 0→P.Carrier):=by
      funext j;exact Fin.elim0 j
    rw [he];rfl
  have ho:value P (one:Term 0) Fin.elim0=smallOne P:=by
    change P.func .succ (fun _=>value P (z:Term 0) Fin.elim0)=smallOne P
    rw [hz];rfl
  constructor
  · refine ⟨smallZero P,?_⟩
    have h:=HU (n:=0) (.eq (len z) z) (by intro x; change Nat.size 0=0; exact Nat.size_zero) Fin.elim0
    change L P (value P z Fin.elim0)=value P z Fin.elim0 at h
    rw [hz] at h;exact h
  · refine ⟨smallOne P,?_⟩
    have h:=HU (n:=0) (.eq (len one) one) (by intro x; change Nat.size 1=1; exact Nat.size_one) Fin.elim0
    change L P (value P one Fin.elim0)=value P one Fin.elim0 at h
    rw [ho] at h;exact h
  · intro a b ha hb
    obtain ⟨u,hu⟩:=ha;obtain ⟨v,hv⟩:=hb
    subst a;subst b
    let t:Term 2:=.app clockAdd ![.var 0,.var 1]
    refine ⟨value P t ![u,v],?_⟩
    have hs(x:Args 2):standardEval x (.eq (len t) (add (len (.var 0)) (len (.var 1)))):=by
      change (evalCode clockAdd (fun j=>evalTerm (![(.var 0:Term 2),.var 1] j) x)).size=(x 0).size+(x 1).size
      rw [eval_vec2];exact clockAdd_exact _ _
    have hm:=HU _ hs ![u,v]
    change L P (value P t ![u,v])=P.func .add (fun j=>value P (![len (.var 0),len (.var 1)] j) ![u,v]) at hm
    have he:(fun j=>value P (![len (.var 0),len (.var 1)] j) ![u,v])=![L P u,L P v]:=by
      funext j;cases j using Fin.cases
      · rfl
      · rename_i j;rw [Fin.eq_zero j];rfl
    rw [he] at hm
    exact hm
  · intro a b ha hb
    obtain ⟨u,hu⟩:=ha;obtain ⟨v,hv⟩:=hb
    subst a;subst b
    let t:Term 2:=.app clockMul ![.var 0,.var 1]
    refine ⟨value P t ![u,v],?_⟩
    have hs(x:Args 2):standardEval x (.eq (len t) (mul (len (.var 0)) (len (.var 1)))):=by
      change (evalCode clockMul (fun j=>evalTerm (![(.var 0:Term 2),.var 1] j) x)).size=(x 0).size*(x 1).size
      rw [eval_vec2];exact clockMul_exact _ _
    have hm:=HU _ hs ![u,v]
    change L P (value P t ![u,v])=P.func .mul (fun j=>value P (![len (.var 0),len (.var 1)] j) ![u,v]) at hm
    have he:(fun j=>value P (![len (.var 0),len (.var 1)] j) ![u,v])=![L P u,L P v]:=by
      funext j;cases j using Fin.cases
      · rfl
      · rename_i j;rw [Fin.eq_zero j];rfl
    rw [he] at hm
    exact hm
  · intro a b h hb
    obtain ⟨w,hw⟩:=hb;subst b
    let t:Term 2:=shortCarrier (.var 1) (.var 0)
    refine ⟨value P t ![a,w],?_⟩
    have hs(x:Args 2):standardEval x (.imp (.le (.var 0) (len (.var 1))) (.eq (len t) (.var 0))):=by
      change x 0≤(x 1).size→(evalTerm t x).size=x 0
      intro h;rw [shortCarrier_exact];exact Nat.min_eq_left h
    exact HU _ hs ![a,w] h

-- Actual standard finite CN recursor, translated to genuine intrinsic
-- binary formation; i is a magnitude, D,b,t are length carriers.
def capAt {n:Nat}(i B T D:Term n):Term n:=
  len (.app (compileCode clockCode) ![shortCarrier D i,B,T])

theorem capAt_exact {n:Nat}(i B T D:Term n)(x:Args n):
    evalTerm (capAt i B T D) x=
      PaperI.capped (evalTerm B x).size (evalTerm T x).size
        (min (evalTerm i x) (evalTerm D x).size):=by
  let z:Args 3:=![evalTerm (shortCarrier D i) x,evalTerm B x,evalTerm T x]
  change (evalCode (compileCode clockCode)
    (fun j=>evalTerm (![shortCarrier D i,B,T] j) x)).size=_
  rw [eval_vec3]
  change (evalCode (compileCode clockCode) z).size=_
  have hr:=compileCode_rep clockCode z
  have hd:decodeEnv (ATG.GrammarVPVSchemes.prepend ATG.PaperII.CanonicalClockFormed.Arg) z=
      ATG.GrammarVPVSchemes.extend (min (evalTerm i x) (evalTerm D x).size)
        (arg (evalTerm B x).size (evalTerm T x).size):=by
    funext j
    cases j using Fin.cases with
    | zero=>exact shortCarrier_exact D i x
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>rw [Fin.eq_zero j];rfl
  have he:=congrArg (fun s:Car Ty.str=>s.val.length) hr
  change (evalCode (compileCode clockCode) z).bits.length=
    ((ATG.GrammarVPVFormation.realizeCode clockCode).run (decodeEnv _ z)).val.length at he
  rw [Nat.size_eq_bits_len,hd,clockCode_exact,List.length_replicate] at he
  exact he

#print axioms msp_size_exact
#print axioms shortCarrier_exact
#print axioms UOpen_smallFacts
#print axioms capAt_exact
end
end G3510
