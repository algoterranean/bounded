import LiteralPrefix3553
import Roster3466
import ClauseD3101
namespace ATG.PAResearch.A3553
open ATG.PAResearch.L3466 ATG.PAResearch.L3458 ATG.PAResearch.L3093
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3370
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C"=>core_of_literal_PA A P
local notation "E"=>expanded A C
local notation "H"=>expanded_base A C
local notation "B"=>expanded_beta A C
local notation "M"=>actual_PA_words A P
local notation "N"=>num M

-- A maximal literal run in arbitrary actual raw window: stop when no
-- genuine complete literal begins at the current next-token address.
-- No close, BlockOK, global grammar, or host parser premise.
def prefixGoodD3553:DFormula:=dand (dle (.var 1) (.var 0)) (dle (.var 0) (.var 5))
def prefixStopD3553:DFormula:=.neg (.ex (.ex (literalApp3101 (.var 0) (.var 1) (.succ (.var 2)) (.var 5) (.var 6) (.var 4) (.var 3))))

theorem prefixGoodExact3553(F m start L d c:A.α):
 feval E (Arithmetic.push d (Arithmetic.push c (cursorEnv3466 A F m start L))) prefixGoodD3553↔leP A c d∧leP A d L:=by
 rw [prefixGoodD3553,Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H]
 rfl

theorem prefixStopExact3553(F m start L d:A.α):
 feval E (Arithmetic.push d (cursorEnv3466 A F m start L)) prefixStopD3553↔
 ¬∃v p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ d) v p:=by
 unfold prefixStopD3553
 change (¬∃v p,feval E (Arithmetic.push p (Arithmetic.push v (Arithmetic.push d (cursorEnv3466 A F m start L)))) (literalApp3101 _ _ _ _ _ _ _))↔_
 simp only [literalAppExact3101 A P]
 rfl

include P in
theorem nextLiteralBound3553(F m start L d v p:A.α)
 (h:RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ d) v p):
 ltP A (A.add d (A.add v (N 3))) L:=by
 have hr:=rawLiteralEnd3093 A P (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ d) v p h
 have hb:ltP A (literalEnd3093 A (A.succ d) v) L:=(strictPA3085 A P _ _).mp hr.1
 have he:literalEnd3093 A (A.succ d) v=A.add d (A.add v (N 3)):=by
   unfold literalEnd3093
   rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0,show N 0=A.zero from rfl,succ_add A C]
   simp only [(C).addS,(C).add0]
 rw [←he];exact hb

include P in
theorem maximalLiteralWalk3553(F m start L:A.α):
 ∃c a b,beta E a b A.zero=A.zero∧
 (∀i,ltP A i c→∃v p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (beta E a b i)) v p∧
      beta E a b (A.succ i)=A.add (beta E a b i) (A.add v (N 3)))∧
 (∀i,leP A i c→leP A (beta E a b i) L)∧
 ¬∃v p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (beta E a b c)) v p:=by
 let ρ:=cursorEnv3466 A F m start L
 have hb:feval E (Arithmetic.push A.zero (Arithmetic.push A.zero ρ)) prefixGoodD3553:=
    (prefixGoodExact3553 A P F m start L _ _).mpr ⟨le_refl A C _,zero_le A C _⟩
 have hs(c d:A.α)(hg:feval E (Arithmetic.push d (Arithmetic.push c ρ)) prefixGoodD3553)
    (hn:¬feval E (Arithmetic.push d ρ) prefixStopD3553):
    ∃y,feval E (Arithmetic.push y (Arithmetic.push d ρ)) cursorEdgeD3466∧
      feval E (Arithmetic.push y (Arithmetic.push (A.succ c) ρ)) prefixGoodD3553:=by
   obtain ⟨hc,hd⟩:=(prefixGoodExact3553 A P F m start L d c).mp hg
   have he:∃v p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ d) v p:=by
     by_contra hn';exact hn ((prefixStopExact3553 A P F m start L d).mpr hn')
   obtain ⟨v,p,hl⟩:=he
   let y:=A.add d (A.add v (N 3))
   have hc1:leP A (A.succ c) (A.succ d):=by
      obtain ⟨r,hr⟩:=hc;exact ⟨r,by rw [succ_add A C,hr]⟩
   have hdy:leP A (A.succ d) y:=by
     apply (succ_le_lt A C _ _).mpr
     exact ⟨A.add v (N 2),by dsimp [y];simp only [numSucc2973 A P 2,(C).addS]⟩
   exact ⟨y,(cursorEdgeExact3466 A P F m start L d y).mpr ⟨v,p,hl,rfl⟩,
     (prefixGoodExact3553 A P F m start L y _).mpr ⟨le_trans A C _ _ _ hc1 hdy,lt_le A _ _ (nextLiteralBound3553 A P F m start L d v p hl)⟩⟩
 obtain ⟨c,a,b,hc,h0,he,hg,hstop⟩:=walkExists3466 A P cursorEdgeD3466 prefixGoodD3553 prefixStopD3553 ρ hb hs L
 have hEdges:∀i,ltP A i c→∃v p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (beta E a b i)) v p∧
      beta E a b (A.succ i)=A.add (beta E a b i) (A.add v (N 3)):=
   fun i hi=>(cursorEdgeExact3466 A P F m start L _ _).mp (he i hi)
 have hFinal:leP A c (beta E a b c)∧leP A (beta E a b c) L:=(prefixGoodExact3553 A P F m start L _ _).mp hg
 refine ⟨c,a,b,h0,hEdges,?_,?_⟩
 · intro i hi
   rcases (le_lt_or_eq A C _ _).mp hi with hl|rfl
   · obtain ⟨v,p,hLit,hNext⟩:=hEdges i hl
     exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (nextLiteralBound3553 A P F m start L _ v p hLit))
   · exact hFinal.2
 · rcases hstop with h|hEq
   · exact (prefixStopExact3553 A P F m start L _).mp h
   · rintro ⟨v,p,hLit⟩
     have hd:ltP A (beta E a b c) L:=lt_le_trans A C _ _ _
       (by exact ⟨A.add v (N 2),by simp only [numSucc2973 A P 2,(C).addS]⟩)
       (lt_le A _ _ (nextLiteralBound3553 A P F m start L _ v p hLit))
     exact lt_not_le A C _ _ hd (by rw [←hEq];exact hFinal.1)

-- Literal roster constructed entirely from the physical word and PA
-- beta collection. The final cursor has NO complete literal, even on
-- malformed input; unlike prior rosterExists3466, no closing token needed.
include P in
theorem maximalLiteralRoster3553(F m start L:A.α):
 ∃g:GrammarRoster3458 A,LiteralPrefixGood3553 A P g F m start L∧
    ¬∃v p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) (A.succ (offset3458 A P g g.count)) v p:=by
 obtain ⟨c,a,b,h0,he,hBound,hStop⟩:=maximalLiteralWalk3553 A P F m start L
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
 refine ⟨g,⟨h0,hBound,?_,hLit⟩,hStop⟩
 intro i hi
 obtain ⟨v,p,hl,hadv⟩:=he i hi
 have hUnique:∀j x y,RawWindowCode M (GlobalRawCode M F m) start L j x→
     RawWindowCode M (GlobalRawCode M F m) start L j y→x=y:=
    fun j x y hx hy=>rawTokenUnique3101 A P F m (A.add start j) x y hx.2 hy.2
 obtain ⟨hv,_⟩:=literalNameUnique3093 A P (RawWindowCode M (GlobalRawCode M F m) start L) _ v p (name3458 A P g i) (pol3458 A P g i) hUnique hl (hLit i hi)
 change beta E a b (A.succ i)=A.add (beta E a b i) (A.add (name3458 A P g i) (N 3))
 rw [←hv];exact hadv


#print axioms prefixGoodExact3553
#print axioms prefixStopExact3553
#print axioms nextLiteralBound3553
#print axioms maximalLiteralWalk3553
#print axioms maximalLiteralRoster3553
end ATG.PAResearch.A3553
