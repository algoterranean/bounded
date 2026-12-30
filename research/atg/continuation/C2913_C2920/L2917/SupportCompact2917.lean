import WitnessScale2909
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2709 ATG.PAResearch.L2669 ATG.PAResearch.L2645
open Arithmetic (feval)
set_option maxHeartbeats 1000000

-- Actual syntactic Hilbert induction support, not just formula rank.
-- The ordinary Peano axiom list is fixed and finite; all variation in
-- arithmetic axioms occurs in the induction constructor.
def inductionSupport2917 {f:DFormula}(p:HilbertPA f):List DFormula:=
  match p with
  | .mp p q=>inductionSupport2917 p++inductionSupport2917 q
  | .all_intro p=>inductionSupport2917 p
  | .induction f=>[f]
  | _=>[]

def stepCount2917 {f:DFormula}(p:HilbertPA f):Nat:=
  match p with
  | .mp p q=>1+stepCount2917 p+stepCount2917 q
  | .all_intro p=>1+stepCount2917 p
  | _=>1

def supported2917 {f:DFormula}(p:HilbertPA f)(S:List DFormula):Prop:=
  ∀a∈inductionSupport2917 p,a∈S

theorem supportSpecialize2917 (f:DFormula)(p:HilbertPA (.all f))(bs:List Bool):
    inductionSupport2917 (compactProof2885 f p bs)=inductionSupport2917 p:=by
  simp [compactProof2885,inductionSupport2917]
theorem stepsSpecialize2917 (f:DFormula)(p:HilbertPA (.all f))(bs:List Bool):
    stepCount2917 (compactProof2885 f p bs)=stepCount2917 p+2:=by
  simp [compactProof2885,stepCount2917]
  omega

-- The same finite induction support and constant proof-tree step count
-- coexist with a linear symbol-weight bound across all compact inputs.
theorem fixedSupportCompact2917(f:DFormula)(p:HilbertPA (.all f)):
    ∃(S:List DFormula)(K C:Nat),∀bs:List Bool,
      ∃q:HilbertPA (compactInstance2893 f bs),
        inductionSupport2917 q=S∧stepCount2917 q=K∧hilbertWeight2885 q≤C*(bs.length+1):=by
  obtain ⟨C,hC⟩:=genericLinear2885 f p
  exact ⟨inductionSupport2917 p,stepCount2917 p+2,C,fun bs=>
    ⟨compactProof2885 f p bs,supportSpecialize2917 f p bs,stepsSpecialize2917 f p bs,hC bs⟩⟩

-- Fixed support proof-size lower bound suffices; no lower bound over
-- every full PA proof simultaneously is needed.
theorem fixedSupportObstruction2917(f:DFormula)
    (lb:∀(S:List DFormula)(C:Nat),∃bs:List Bool,
      ∀q:HilbertPA (compactInstance2893 f bs),supported2917 q S→
          C*(bs.length+1)<hilbertWeight2885 q):
    ¬Nonempty (HilbertPA (.all f)):=by
  rintro ⟨p⟩
  obtain ⟨S,K,C,H⟩:=fixedSupportCompact2917 f p
  obtain ⟨bs,hb⟩:=lb S C
  obtain ⟨q,hs,_,hw⟩:=H bs
  apply (Nat.not_lt_of_ge hw)
  apply hb q
  intro a ha
  rwa [hs] at ha

theorem fixedSupportStepObstruction2917(f:DFormula)
    (lb:∀(S:List DFormula)(K:Nat),∃bs:List Bool,
      ∀q:HilbertPA (compactInstance2893 f bs),supported2917 q S→K<stepCount2917 q):
    ¬Nonempty (HilbertPA (.all f)):=by
  rintro ⟨p⟩
  obtain ⟨S,K,C,H⟩:=fixedSupportCompact2917 f p
  obtain ⟨bs,hb⟩:=lb S K
  obtain ⟨q,hs,hk,_⟩:=H bs
  have hh:=hb q (by intro a ha;rwa [hs] at ha)
  omega

#print axioms supportSpecialize2917
#print axioms stepsSpecialize2917
#print axioms fixedSupportCompact2917
#print axioms fixedSupportObstruction2917
#print axioms fixedSupportStepObstruction2917
end ATG.PAResearch.L2781
