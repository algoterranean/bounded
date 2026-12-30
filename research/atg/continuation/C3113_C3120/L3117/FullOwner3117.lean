import DelimiterUnique3117
import OwnerPacked3109
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- Terminal satisfied-input branch: at EOF the machine scans no more
-- tokens, accepts state 66, retaining its input head and work origin.
-- If an earlier clause fails this EOF segment is unreachable; that
-- separate active-prefix obligation is not asserted here.
def eofRowD3117(first final:Bool):DFormula:=
  dand (.eq (.var 4) (if final then .succ (.var 0) else .var 0))
    (dand (.eq (.var 3) (.succ (.mul (nTerm3101 3) (.var 6))))
      (dand (eqNum3101 (.var 2) (if final then 66 else base (if first then 0 else 1))) (.eq (.var 1) .zero)))
def eofD3117:DFormula:=
  .ex (dand (chronoApp3101 (.var 0) (.var 6) (.var 8) (.var 9))
    (boolCases3109 (fun first=>dand (guardBool3109 first (.eq (.var 6) .zero)) (boolCases3109 (eofRowD3117 first)))))
def eofRel3117(p s h row N u v:A.α):Prop:=
  ∃r0, r0=parserTime3093 A P u v N∧
    ∃first final:Bool,(first=true↔N=A.zero)∧
      row=(if final then A.succ r0 else r0)∧
      h=A.succ (A.mul (num M 3) N)∧s=num M (if final then 66 else base (if first then 0 else 1))∧p=A.zero

include P in
theorem eofExact3117(p s h row F N x u v:A.α):
    feval E (literalOwnerEnv3109 A p s h row F N x u v) eofD3117↔eofRel3117 A P p s h row N u v:=by
  unfold eofD3117 eofRel3117
  change (∃r0,feval E (Arithmetic.push r0 (literalOwnerEnv3109 A p s h row F N x u v)) (dand _ _))↔_
  apply exists_congr;intro r0
  rw [Arithmetic.dand_eval,chronoAppExact3101 A P,boolCasesExact3109 A P]
  apply and_congr Iff.rfl
  apply exists_congr;intro first
  rw [Arithmetic.dand_eval,guardBoolExact3109 A P,boolCasesExact3109 A P]
  constructor
  · rintro ⟨hf,final,he⟩
    refine ⟨final,hf,?_⟩
    unfold eofRowD3117 at he
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,eqNumEval3101 A P] at he
    have h3:A.succ (A.succ (A.succ A.zero))=num M 3:=by
      rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0];rfl
    change _∧h=A.succ (A.mul (A.succ (A.succ (A.succ A.zero))) N)∧_∧_ at he
    rw [h3] at he
    cases final <;> exact he
  · rintro ⟨final,hf,he⟩
    refine ⟨hf,final,?_⟩
    unfold eofRowD3117
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,eqNumEval3101 A P]
    have h3:A.succ (A.succ (A.succ A.zero))=num M 3:=by
      rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0];rfl
    change _∧h=A.succ (A.mul (A.succ (A.succ (A.succ A.zero))) N)∧_∧_
    rw [h3]
    cases final <;> exact he

include P in
theorem eofUnique3117(p s h row N u v p' s' h':A.α)
    (g:eofRel3117 A P p s h row N u v)(g':eofRel3117 A P p' s' h' row N u v):
    p=p'∧s=s'∧h=h':=by
  obtain ⟨r0,hr,first,final,hf,ht,hh,hs,hp⟩:=g
  obtain ⟨r0',hr',first',final',hf',ht',hh',hs',hp'⟩:=g'
  have hr0:r0=r0':=hr.trans hr'.symm
  subst r0'
  have firstEq:first=first':=by cases first <;> cases first' <;> simp at hf hf' ⊢ <;> contradiction
  rw [hr] at ht
  have hne:parserTime3093 A P u v N≠A.succ (parserTime3093 A P u v N):=by
    intro he
    have hh:=lt_self_succ A C (parserTime3093 A P u v N)
    rw [←he] at hh
    exact ATG.PAResearch.L2525.lt_irrefl A C _ hh
  have finalEq:final=final':=by
    cases final <;> cases final' <;> simp at ht ht' ⊢
    · exact False.elim (hne (ht.symm.trans ht'))
    · exact False.elim (hne (ht'.symm.trans ht))
  subst first';subst final'
  exact ⟨hp.trans hp'.symm,hs.trans hs'.symm,hh.trans hh'.symm⟩

include P in
theorem eofBound3117(p s h row N u v:A.α)(g:eofRel3117 A P p s h row N u v):
    leP A (parserTime3093 A P u v N) row:=by
  obtain ⟨r0,hr,first,final,hf,ht,hh,hs,hp⟩:=g
  rw [←hr,ht]
  cases final
  · exact le_refl A C _
  · exact lt_le A _ _ (lt_self_succ A C _)

#print axioms eofExact3117
#print axioms eofUnique3117
#print axioms eofBound3117
end ATG.PAResearch.L2781

namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

def fullOwnerD3117:DFormula:=dor literalOwnerD3109 (dor delimOwnerD3117 eofD3117)
def fullOwnerRel3117(p s h row F N x u v:A.α):Prop:=
  literalOwnerRel3109 A P p s h row F N x u v∨delimOwnerRel3117 A P p s h row F N x u v∨eofRel3117 A P p s h row N u v

include P in
theorem fullOwnerExact3117(p s h row F N x u v:A.α):
    feval E (literalOwnerEnv3109 A p s h row F N x u v) fullOwnerD3117↔fullOwnerRel3117 A P p s h row F N x u v:=by
  unfold fullOwnerD3117 fullOwnerRel3117
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,literalOwnerExact3109 A P,delimOwnerExact3117 A P,eofExact3117 A P]

include P in
theorem preEOFBound3117(F N x u v row p s h:A.α)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (g:literalOwnerRel3109 A P p s h row F N x u v∨delimOwnerRel3117 A P p s h row F N x u v):
    ltP A row (parserTime3093 A P u v N):=by
  rcases g with g|g
  · obtain ⟨start,L,i,a,pol,r0,hc,hl,hr,sat,pos,val,hs,hp,hv,hg⟩:=g
    obtain ⟨hn,hf⟩:=literalTimeSpan3109 A P F N start L i a pol u v hcount hl
    obtain ⟨_,hhi⟩:=literalPhaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ hg
    rw [hr,hf] at hhi
    exact lt_le_trans A C _ _ _ hhi (parserTimeMono3109 A P F N u v _ _ hcount hn (le_refl A C _))
  · obtain ⟨start,L,i,r0,hc,hr,hg⟩:=g
    obtain ⟨hn,_,hhi⟩:=delimSpan3117 A P _ _ _ _ _ _ _ _ _ _ _ _ _ hcount hg hr
    exact lt_le_trans A C _ _ _ hhi (parserTimeMono3109 A P F N u v _ _ hcount hn (le_refl A C _))

include P in
theorem fullOwnerUnique3117(F N x u v row p s h p' s' h':A.α)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (g:fullOwnerRel3117 A P p s h row F N x u v)(g':fullOwnerRel3117 A P p' s' h' row F N x u v):
    p=p'∧s=s'∧h=h':=by
  rcases g with g|g|g <;> rcases g' with g'|g'|g'
  · exact literalOwnerUnique3109 A P _ _ _ _ _ _ _ _ _ _ _ _ hc g g'
  · exact False.elim (literalDelimiterDisjoint3117 A P _ _ _ _ _ _ _ _ _ _ _ _ hc g g')
  · exact False.elim (lt_not_le A C _ _ (preEOFBound3117 A P _ _ _ _ _ _ _ _ _ hc (Or.inl g)) (eofBound3117 A P _ _ _ _ _ _ _ g'))
  · exact False.elim (literalDelimiterDisjoint3117 A P _ _ _ _ _ _ _ _ _ _ _ _ hc g' g)
  · exact delimOwnerUnique3117 A P _ _ _ _ _ _ _ _ _ _ _ _ hc g g'
  · exact False.elim (lt_not_le A C _ _ (preEOFBound3117 A P _ _ _ _ _ _ _ _ _ hc (Or.inr g)) (eofBound3117 A P _ _ _ _ _ _ _ g'))
  · exact False.elim (lt_not_le A C _ _ (preEOFBound3117 A P _ _ _ _ _ _ _ _ _ hc (Or.inl g')) (eofBound3117 A P _ _ _ _ _ _ _ g))
  · exact False.elim (lt_not_le A C _ _ (preEOFBound3117 A P _ _ _ _ _ _ _ _ _ hc (Or.inr g')) (eofBound3117 A P _ _ _ _ _ _ _ g))
  · exact eofUnique3117 A P _ _ _ _ _ _ _ _ _ _ g g'

include P in
theorem fullOwnersPacked3117(F N x u v T origin:A.α)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true))∧
      ∀row p s h,leP A (A.add origin row) T→fullOwnerRel3117 A P p s h row F N x u v→
        RowFrame3021 A P q b (A.mul (num M 3) N) T x W (A.add origin row) h s p A.zero:=by
  let ρ:A.Env:=Arithmetic.push F (Arithmetic.push N (Arithmetic.push x (Arithmetic.push u (fun _=>v))))
  obtain ⟨W,hst,hrank,hframe⟩:=scheduleGrid3085 A P (A.mul (num M 3) N) T x origin fullOwnerD3117 ρ
  refine ⟨W,hst,hrank,?_⟩
  intro row p s h hrow ho
  have hsrc:scheduleAt3085 A P fullOwnerD3117 ρ row h s p:=(fullOwnerExact3117 A P p s h row F N x u v).mpr ho
  refine hframe _ _ _ _ hrow hsrc ?_
  intro h' s' p' hg
  have ho':fullOwnerRel3117 A P p' s' h' row F N x u v:=(fullOwnerExact3117 A P p' s' h' row F N x u v).mp hg
  obtain ⟨hp,hs,hh⟩:=fullOwnerUnique3117 A P F N x u v row p' s' h' p s h hc ho' ho
  exact ⟨hh,hs,hp⟩

#print axioms fullOwnerExact3117
#print axioms preEOFBound3117
#print axioms fullOwnerUnique3117
#print axioms fullOwnersPacked3117
end ATG.PAResearch.L2781
