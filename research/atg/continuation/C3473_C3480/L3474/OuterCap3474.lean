import OuterWalk3474
namespace ATG.PAResearch.L3474
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3458 ATG.PAResearch.L3466
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

def CapInClause3474(F m t L width:A.α):Prop:=
 ∃i a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) i a p∧A.succ a=width
def CapPrefix3474(F m t width:A.α):Prop:=
 ∃s L,ltP A s t∧ActualClause3474 A P F m s L∧CapInClause3474 A P F m s L width
-- free [t,L,width,F,m], bind i,a,p.
def capInD3474:DFormula:=.ex (.ex (.ex (dand
   (literalApp3101 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 7) (.var 6))
   (.eq (.succ (.var 1)) (.var 5)))))
def capInEnv3474(A:Arithmetic.{0})(t L width F m:A.α):A.Env:=
  Arithmetic.push t (Arithmetic.push L (Arithmetic.push width (outerEnv3474 A F m)))
theorem capInExact3474(F m t L width:A.α):
 feval E (capInEnv3474 A t L width F m) capInD3474↔CapInClause3474 A P F m t L width:=by
 unfold capInD3474 CapInClause3474
 change (∃i a p,feval E (Arithmetic.push p (Arithmetic.push a (Arithmetic.push i (capInEnv3474 A t L width F m)))) (dand _ _))↔_
 simp only [Arithmetic.dand_eval,literalAppExact3101 A P];rfl
def capInMap3474(t L width F m:PATerm):TS
 | 0 => t
 | 1 => L
 | 2 => width
 | 3 => F
 | _ => m
def capInApp3474(t L width F m:PATerm):DFormula:=substF (capInMap3474 t L width F m) capInD3474
theorem capInAppExact3474(ρ:A.Env)(t L width F m:PATerm):
 feval E ρ (capInApp3474 t L width F m)↔CapInClause3474 A P (teval E ρ F) (teval E ρ m) (teval E ρ t) (teval E ρ L) (teval E ρ width):=by
 unfold capInApp3474;rw [Arithmetic.substF_eval]
 have hm:Arithmetic.envT E ρ (capInMap3474 t L width F m)=capInEnv3474 A (teval E ρ t) (teval E ρ L) (teval E ρ width) (teval E ρ F) (teval E ρ m):=by
   funext i;rcases i with _|_|_|_|i <;> rfl
 rw [hm,capInExact3474 A P]
-- free [d,width,F,m]; bind s,L.
def capPrefixD3474:DFormula:=.ex (.ex (dand (dlt (.var 1) (.var 2))
  (dand (actualClauseD3474 (.var 1) (.var 0) (.var 5) (.var 4))
    (capInApp3474 (.var 1) (.var 0) (.var 3) (.var 4) (.var 5)))))
def capPrefixEnv3474(A:Arithmetic.{0})(d width F m:A.α):A.Env:=
 Arithmetic.push d (Arithmetic.push width (outerEnv3474 A F m))
theorem capPrefixExact3474(F m d width:A.α):
 feval E (capPrefixEnv3474 A d width F m) capPrefixD3474↔CapPrefix3474 A P F m d width:=by
 unfold capPrefixD3474 CapPrefix3474
 change (∃s L,feval E (Arithmetic.push L (Arithmetic.push s (capPrefixEnv3474 A d width F m))) (dand _ _))↔_
 simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,actualClauseExact3474 A P,capInAppExact3474 A P];rfl
def capPrefixMap3474(d width F m:PATerm):TS
 | 0 => d
 | 1 => width
 | 2 => F
 | _ => m
def capPrefixApp3474(d width F m:PATerm):DFormula:=substF (capPrefixMap3474 d width F m) capPrefixD3474
theorem capPrefixAppExact3474(ρ:A.Env)(d width F m:PATerm):
 feval E ρ (capPrefixApp3474 d width F m)↔CapPrefix3474 A P (teval E ρ F) (teval E ρ m) (teval E ρ d) (teval E ρ width):=by
 unfold capPrefixApp3474;rw [Arithmetic.substF_eval]
 have hm:Arithmetic.envT E ρ (capPrefixMap3474 d width F m)=capPrefixEnv3474 A (teval E ρ d) (teval E ρ width) (teval E ρ F) (teval E ρ m):=by
   funext i;rcases i with _|_|_|i <;> rfl
 rw [hm,capPrefixExact3474 A P]
include P in
theorem capUpdate3474(F m t L width:A.α)(h:ActualClause3474 A P F m t L):
 CapPrefix3474 A P F m (A.add t L) width↔CapPrefix3474 A P F m t width∨CapInClause3474 A P F m t L width:=by
 have hLt:ltP A t (A.add t L):=by
   obtain ⟨d,hd⟩:=h.1;rw [zero_add A C] at hd;exact ⟨d,by rw [hd]⟩
 constructor
 · rintro ⟨s,K,hs,hK,hcap⟩
   rcases trichotomy A C s t with hl|he|hg
   · exact Or.inl ⟨s,K,hl,hK,hcap⟩
   · subst s
     have he:=clauseLengthUnique3474 A P F m t L K h.2.2 hK.2.2
     exact Or.inr (he.symm ▸ hcap)
   · have hh:=clauseDisjoint3093 A P _ t L s K h.2.2 hK.2.2 hg
     exact False.elim (lt_not_le A C _ _ hs hh)
 · rintro (⟨s,K,hs,hK,hcap⟩|hcap)
   · exact ⟨s,K,lt_trans A C _ _ _ hs hLt,hK,hcap⟩
   · exact ⟨t,L,hLt,h,hcap⟩

#print axioms capInExact3474
#print axioms capInAppExact3474
#print axioms capPrefixExact3474
#print axioms capPrefixAppExact3474
#print axioms capUpdate3474
end ATG.PAResearch.L3474
