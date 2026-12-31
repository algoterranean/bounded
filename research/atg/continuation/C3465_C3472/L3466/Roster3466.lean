import Cursor3466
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
local notation "B" => expanded_beta A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- [out,i,a,b,F,m,start,L], bind cursor d and polarity p.
def nameCollectD3466:DFormula:=.ex (.ex
  (dand (dbeta (.var 4) (.var 5) (.var 3) (.var 1))
    (literalApp3101 (.var 0) (.var 2) (.succ (.var 1)) (.var 8) (.var 9) (.var 7) (.var 6))))
def nameEnv3466(A:Arithmetic.{0})(a b F m start L:A.α):A.Env:=
  Arithmetic.push a (Arithmetic.push b (cursorEnv3466 A F m start L))

theorem nameCollectExact3466(a b F m start L i out:A.α):
  feval E (Arithmetic.push out (Arithmetic.push i (nameEnv3466 A a b F m start L))) nameCollectD3466↔
    ∃p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (beta E a b i)) out p:=by
  unfold nameCollectD3466
  change (∃d p,feval E (Arithmetic.push p (Arithmetic.push d (Arithmetic.push out (Arithmetic.push i (nameEnv3466 A a b F m start L))))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,literalAppExact3101 A P]
  change (∃d p,d=beta E a b i∧RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ d) out p)↔_
  constructor
  · rintro ⟨d,p,rfl,h⟩;exact ⟨p,h⟩
  · rintro ⟨p,h⟩;exact ⟨_,p,rfl,h⟩

-- [out,i,na,nb,a,b,F,m,start,L], bind name v and cursor d.
def polCollectD3466:DFormula:=.ex (.ex
  (dand (dbeta (.var 4) (.var 5) (.var 3) (.var 1))
    (dand (dbeta (.var 6) (.var 7) (.var 3) (.var 0))
      (literalApp3101 (.var 2) (.var 1) (.succ (.var 0)) (.var 10) (.var 11) (.var 9) (.var 8)))))
def polEnv3466(A:Arithmetic.{0})(na nb a b F m start L:A.α):A.Env:=
  Arithmetic.push na (Arithmetic.push nb (nameEnv3466 A a b F m start L))

theorem polCollectExact3466(na nb a b F m start L i out:A.α):
  feval E (Arithmetic.push out (Arithmetic.push i (polEnv3466 A na nb a b F m start L))) polCollectD3466↔
    RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (beta E a b i)) (beta E na nb i) out:=by
  unfold polCollectD3466
  change (∃v d,feval E (Arithmetic.push d (Arithmetic.push v (Arithmetic.push out (Arithmetic.push i (polEnv3466 A na nb a b F m start L))))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,literalAppExact3101 A P]
  change (∃v d,v=beta E na nb i∧d=beta E a b i∧RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ d) v out)↔_
  constructor
  · rintro ⟨v,d,rfl,rfl,h⟩;exact h
  · intro h;exact ⟨_,_,rfl,rfl,h⟩

include P in
theorem rosterExists3466(F m start L width:A.α)
  (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L))
  (hWidth:∀i a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) i a p→ltP A a width):
  ∃g:GrammarRoster3458 A,GrammarRosterGood3458 A P g F m start L width:=by
  obtain ⟨c,a,b,h0,he,hclose⟩:=cursorWalk3466 A P F m start L hGrammar
  let ρ:=nameEnv3466 A a b F m start L
  obtain ⟨na,nb,hn⟩:=collect_internal E H B (expanded_induction A C)
    (fun k hk=>(zero_or_succ A C k).resolve_left hk) nameCollectD3466 ρ c
    (by intro i hi;obtain ⟨v,p,hl,_⟩:=he i hi
        exact ⟨v,(nameCollectExact3466 A P a b F m start L i v).mpr ⟨p,hl⟩⟩)
  let σ:=polEnv3466 A na nb a b F m start L
  obtain ⟨pa,pb,hp⟩:=collect_internal E H B (expanded_induction A C)
    (fun k hk=>(zero_or_succ A C k).resolve_left hk) polCollectD3466 σ c
    (by intro i hi;obtain ⟨p,hl⟩:=(nameCollectExact3466 A P a b F m start L i _).mp (hn i hi)
        exact ⟨p,(polCollectExact3466 A P na nb a b F m start L i p).mpr hl⟩)
  let g:GrammarRoster3458 A:=⟨c,a,b,na,nb,pa,pb⟩
  have hLit(i:A.α)(hi:ltP A i c):RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (offset3458 A P g i)) (name3458 A P g i) (pol3458 A P g i):=
    (polCollectExact3466 A P na nb a b F m start L i _).mp (hp i hi)
  have hOff(i:A.α)(hi:leP A i c):leP A (offset3458 A P g i) L:=by
    have hlt:ltP A (A.succ (offset3458 A P g i)) L:=by
      rcases (le_lt_or_eq A C _ _).mp hi with hlt|heq
      · rcases (hLit i hlt).1 with h|h <;> exact (strictPA3085 A P _ _).mp h.2.1
      · subst i;exact (strictPA3085 A P _ _).mp hclose.1
    exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (lt_le A _ _ hlt)
  refine ⟨g,⟨h0,hOff,?_,hLit,fun i hi=>hWidth _ _ _ (hLit i hi),hclose⟩⟩
  intro i hi
  obtain ⟨v,p,hl,hadv⟩:=he i hi
  obtain ⟨hv,_⟩:=literalNameUnique3093 A P (RawWindowCode M (GlobalRawCode M F m) start L) _ v p (name3458 A P g i) (pol3458 A P g i) hGrammar.1.2.2 hl (hLit i hi)
  change beta E a b (A.succ i)=A.add (beta E a b i) (A.add (name3458 A P g i) (N 3))
  rw [←hv];exact hadv

#print axioms nameCollectExact3466
#print axioms polCollectExact3466
#print axioms rosterExists3466
end ATG.PAResearch.L3466
