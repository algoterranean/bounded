import Walk3466
namespace ATG.PAResearch.L3466
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3458
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

def cursorEnv3466(A:Arithmetic.{0})(F m start L:A.α):A.Env:=
  fun i=>if i=0 then F else if i=1 then m else if i=2 then start else L
-- [d,F,m,start,L]
def stopD3466:DFormula:=windowApp3101 (nTerm3101 1) (.succ (.var 0)) (.var 3) (.var 4) (.var 2) (.var 1)
-- [d,c,F,m,start,L] (+ bound polarity/name)
def cursorGoodD3466:DFormula:=dand (dle (.var 1) (.var 0))
  (dor (windowApp3101 (nTerm3101 1) (.succ (.var 0)) (.var 4) (.var 5) (.var 3) (.var 2))
    (.ex (.ex (literalApp3101 (.var 0) (.var 1) (.succ (.var 2)) (.var 6) (.var 7) (.var 5) (.var 4)))))
-- [y,d,F,m,start,L]
def cursorEdgeD3466:DFormula:=.ex (.ex (dand
  (literalApp3101 (.var 0) (.var 1) (.succ (.var 3)) (.var 6) (.var 7) (.var 5) (.var 4))
  (.eq (.var 2) (.add (.var 3) (.add (.var 1) (nTerm3101 3))))))

theorem stopExact3466(F m start L d:A.α):
  feval E (Arithmetic.push d (cursorEnv3466 A F m start L)) stopD3466↔
  (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ d) (nv M 1):=by
  rw [stopD3466,windowAppExact3101 A P,nTermEval3101 A P,numNV3085 A P]
  rfl

theorem cursorGoodExact3466(F m start L d c:A.α):
  feval E (Arithmetic.push d (Arithmetic.push c (cursorEnv3466 A F m start L))) cursorGoodD3466↔
  leP A c d ∧ ((RawWindowCode M (GlobalRawCode M F m) start L) (A.succ d) (nv M 1)∨∃a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ d) a p):=by
  rw [cursorGoodD3466,Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dor_eval,windowAppExact3101 A P,nTermEval3101 A P,numNV3085 A P]
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  change (∃a p,feval E (Arithmetic.push p (Arithmetic.push a (Arithmetic.push d (Arithmetic.push c (cursorEnv3466 A F m start L))))) (literalApp3101 _ _ _ _ _ _ _))↔_
  simp only [literalAppExact3101 A P]
  rfl

theorem cursorEdgeExact3466(F m start L d y:A.α):
  feval E (Arithmetic.push y (Arithmetic.push d (cursorEnv3466 A F m start L))) cursorEdgeD3466↔
  ∃a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ d) a p∧y=A.add d (A.add a (N 3)):=by
  unfold cursorEdgeD3466
  change (∃a p,feval E (Arithmetic.push p (Arithmetic.push a (Arithmetic.push y (Arithmetic.push d (cursorEnv3466 A F m start L))))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,literalAppExact3101 A P]
  have h(a p:A.α):Arithmetic.teval E (Arithmetic.push p (Arithmetic.push a (Arithmetic.push y (Arithmetic.push d (cursorEnv3466 A F m start L))))) (nTerm3101 3)=N 3:=nTermEval3101 A P _ _
  constructor
  · rintro ⟨a,p,hl,he⟩
    refine ⟨a,p,hl,?_⟩
    change y=A.add d (A.add a (Arithmetic.teval E _ (nTerm3101 3))) at he
    rwa [h a p] at he
  · rintro ⟨a,p,hl,he⟩
    refine ⟨a,p,hl,?_⟩
    change y=A.add d (A.add a (Arithmetic.teval E _ (nTerm3101 3)))
    rwa [h a p]

-- A literal must end strictly before the unique closing token.
include P in
theorem literalEndBound3466(F m start L endp i a p:A.α)
  (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L))(hend:sc M endp=L)(hclose:(RawWindowCode M (GlobalRawCode M F m) start L) endp (nv M 1))
  (h:RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) i a p):ltP A (literalEnd3093 A i a) endp:=by
  have hEnd:=rawLiteralEnd3093 A P (RawWindowCode M (GlobalRawCode M F m) start L) i a p h
  have hlt:ltP A (literalEnd3093 A i a) L:=(strictPA3085 A P _ _).mp hEnd.1
  rw [←hend,scEq3005 A P] at hlt
  have hle:leP A (literalEnd3093 A i a) endp:=(lt_succ_le A C _ _).mp hlt
  apply (strictPA3085 A P _ _).mp
  refine ⟨hle,?_⟩
  intro he
  rw [he] at hEnd
  have bad:=hGrammar.1.2.2 _ _ _ hEnd hclose
  rw [numNV3085 A P,numNV3085 A P] at bad
  have :5=1:=numInj2981 A P bad
  omega

include P in
theorem cursorOwner3466(F m start L d a p:A.α)
  (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L))(hLit:RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ d) a p):
  (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (A.add d (A.add a (N 3)))) (nv M 1)∨
    ∃v z,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (A.add d (A.add a (N 3)))) v z:=by
  obtain ⟨endp,hEnd,_,hClose,_⟩:=hGrammar.2
  have hClose' : (RawWindowCode M (GlobalRawCode M F m) start L) endp (nv M 1):=by
    rw [numNV3085 A P,←oneNum3370 A P];exact hClose

  have hbound:=literalEndBound3466 A P F m start L endp (A.succ d) a p hGrammar hEnd hClose' hLit
  have hnext:=nextOwner3458 A P (RawWindowCode M (GlobalRawCode M F m) start L) L endp (A.succ d) a p hGrammar hEnd hLit hbound
  have he:A.succ (literalEnd3093 A (A.succ d) a)=A.succ (A.add d (A.add a (N 3))):=by
    unfold literalEnd3093
    rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0,show N 0=A.zero from rfl,succ_add A C]
    simp only [(C).addS,(C).add0]
  rw [he] at hnext
  rcases hnext with h|h
  · exact Or.inl (h ▸ hClose')
  · exact Or.inr h

include P in
theorem cursorWalk3466(F m start L:A.α)(hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L)):
  ∃c a b,beta E a b A.zero=A.zero ∧
    (∀i,ltP A i c→∃v p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (beta E a b i)) v p∧
      beta E a b (A.succ i)=A.add (beta E a b i) (A.add v (N 3)))∧
    (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (beta E a b c)) (nv M 1):=by
  let ρ:=cursorEnv3466 A F m start L
  obtain ⟨endp,hEnd,_,hClose,_⟩:=hGrammar.2
  have hClose' : (RawWindowCode M (GlobalRawCode M F m) start L) endp (nv M 1):=by
    rw [numNV3085 A P,←oneNum3370 A P];exact hClose

  have hb:feval E (Arithmetic.push A.zero (Arithmetic.push A.zero ρ)) cursorGoodD3466:=by
    apply (cursorGoodExact3466 A P F m start L _ _).mpr
    refine ⟨le_refl A C _,?_⟩
    have h:=firstOwner3458 A P (RawWindowCode M (GlobalRawCode M F m) start L) L endp hGrammar hEnd
    rw [show (M).one=A.succ A.zero from (oneNum3370 A P).trans (numSucc2973 A P 0)] at h
    rcases h with he|hl
    · exact Or.inl (he ▸ hClose')
    · exact Or.inr hl
  have hs(c d:A.α)(hg:feval E (Arithmetic.push d (Arithmetic.push c ρ)) cursorGoodD3466)
    (hn:¬feval E (Arithmetic.push d ρ) stopD3466):
    ∃y,feval E (Arithmetic.push y (Arithmetic.push d ρ)) cursorEdgeD3466∧feval E (Arithmetic.push y (Arithmetic.push (A.succ c) ρ)) cursorGoodD3466:=by
    obtain ⟨hc,hh⟩:=(cursorGoodExact3466 A P F m start L d c).mp hg
    obtain ⟨a,p,hl⟩:=hh.resolve_left (fun h=>hn ((stopExact3466 A P F m start L d).mpr h))
    let y:=A.add d (A.add a (N 3))
    refine ⟨y,(cursorEdgeExact3466 A P F m start L d y).mpr ⟨a,p,hl,rfl⟩,
      (cursorGoodExact3466 A P F m start L y (A.succ c)).mpr ⟨?_,cursorOwner3466 A P F m start L d a p hGrammar hl⟩⟩
    have hc1:leP A (A.succ c) (A.succ d):=by
      obtain ⟨r,hr⟩:=hc
      exact ⟨r,by rw [succ_add A C,hr]⟩
    apply le_trans A C _ _ _ hc1
    dsimp [y]
    exact (succ_le_lt A C _ _).mpr ⟨A.add a (N 2),by simp only [numSucc2973 A P 2,(C).addS]⟩
  obtain ⟨c,a,b,hc,h0,he,hg,hstop⟩:=walkExists3466 A P cursorEdgeD3466 cursorGoodD3466 stopD3466 ρ hb hs L
  refine ⟨c,a,b,h0,fun i hi=>(cursorEdgeExact3466 A P F m start L _ _).mp (he i hi),?_⟩
  rcases hstop with h|hEq
  · exact (stopExact3466 A P F m start L _).mp h
  · obtain ⟨hc',hh⟩:=(cursorGoodExact3466 A P F m start L _ _).mp hg
    rcases hh with h|⟨v,p,hl⟩
    · exact h
    · have hSign:(RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (beta E a b c)) (nv M 3)∨(RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (beta E a b c)) (nv M 2):=by
        rcases hl.1 with h|h;exact Or.inl h.2;exact Or.inr h.2
      have hlt:ltP A (A.succ (beta E a b c)) L:=by
        rcases hSign with h|h <;> exact (strictPA3085 A P _ _).mp h.1
      subst c
      exact False.elim (lt_not_le A C _ _ hlt (le_trans A C _ _ _ hc' (lt_le A _ _ (lt_self_succ A C _))))

#print axioms stopExact3466
#print axioms cursorGoodExact3466
#print axioms cursorEdgeExact3466
#print axioms literalEndBound3466
#print axioms cursorOwner3466
#print axioms cursorWalk3466
end ATG.PAResearch.L3466
