import RankGrid2997
namespace ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def shapeI2997(M:Model)(q b n T i:M.Num)(W:M.Str):Prop:=
  (∃s,M.le s (sc M q)∧∀j,M.le j (sc M q)→(M.bit (stateAtI M q b n T i j) W↔j=s))∧
  (∃h,M.le h (sc M n)∧∀j,M.le j (sc M n)→(M.bit (inputAtI M q b n T i j) W↔j=h))∧
  ∀j,M.le j (num M 5)→ltI M j (num M 5)→
    (∃p,M.le p i∧M.le p T∧∀r,M.le r T→(M.bit (headAtI M q b n T i j r) W↔r=p))∧
    ∀p,M.le p T→∃v,M.le v (num M 2)∧pairAtI M W (cellAtI M q b n T i j p) v

theorem shapeExact2997(M:Model)(q b n T i:M.Num)(E W F:M.Str)
    (hz:∀a,M.add a M.zero=a)(ha:∀a b c,M.add (M.add a b) c=M.add a (M.add b c)):
    Eval M (stepEnvI M q b n T i M.zero) (stringsI M E W F)
      (dynShape .decision (free 4) 0)↔shapeI2997 M q b n T i W:=by
  simp [dynShape,hotExists,hotAccess,existsN,all,iff,imp,lt,twoBitValue,
    Eval,evalTerm,stepEnvI,stringsI,free,eq,le,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,
    numeral,evalNumeral,push,dynHead,dynCell,dynBase,
    dynState,dynIn,dynFields,rankAddr,dynRowSize,dynRankSize,dynOutBase,dynCellBase,dynHeadBase,
    dynT,dynB,dynN,dynQ,dynK,tapes,fields,ltI,rowSizeI,rowBaseI,headAtI,
    cellAtI,pairAtI,sc,stateAtI,inputAtI,shapeI2997,← iff_iff_implies_and_implies,
    and_imp,and_assoc, hz,ha]

#print axioms shapeExact2997
end ATG.PAResearch.NativeDynamic2957

namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem tapeZeroValid2997(q b n T x W row k p:A.α)(hp:leP A p T)
    (h:linkedTape2957 A P q b n T row x k W):
    ∃v,leP A v (num M 2)∧pairAtI M W (cellAtI M q b n T row A.zero p) v:=by
  obtain ⟨hl,hh⟩:=h p hp
  rcases zero_or_succ A C p with rfl|⟨j,rfl⟩
  · exact ⟨A.zero,zero_le A C _,Or.inl ⟨rfl,fun hb=>originBlank2957 A P x n k _ (Or.inl rfl) (hl.mp hb),
      fun hb=>originBlank2957 A P x n k _ (Or.inr rfl) (hh.mp hb)⟩⟩
  · by_cases hj:ltP A j n
    · by_cases ht:leP A k j∧(M).bit j x
      · exact ⟨num M 2,le_refl A C _,Or.inr (Or.inr ⟨rfl,
          hl.mpr ((tapeAtTrue2949 A P _ _ _ _ hj).mpr ht),
          fun hb=>((tapeAtFalse2949 A P _ _ _ _ hj).mp (hh.mp hb)) ht⟩)⟩
      · exact ⟨oneA A,by rw [←show num M 1=oneA A from zero_add A C _];exact numMono2965 A P 1 2 (by decide),
          Or.inr (Or.inl ⟨rfl,fun hb=>ht ((tapeAtTrue2949 A P _ _ _ _ hj).mp (hl.mp hb)),
            hh.mpr ((tapeAtFalse2949 A P _ _ _ _ hj).mpr ht)⟩)⟩
    · have hn:=not_lt_le A C _ _ hj
      exact ⟨A.zero,zero_le A C _,Or.inl ⟨rfl,
        fun hb=>tapeAfterBlank2949 A P x n k j _ hn (Or.inl rfl) (hl.mp hb),
        fun hb=>tapeAfterBlank2949 A P x n k j _ hn (Or.inr rfl) (hh.mp hb)⟩⟩

include P in
theorem shiftedShape2997(q b n T x W h s start k:A.α)
    (hs:leP A s (A.succ q))(hh:leP A h (A.succ n))
    (hstart:leP A (oneA A) start)(hk:ltP A k T)
    (hctrl:∀off,ltP A off (cellBase2965 A P q n T)→
      ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) (A.add start k) off) W↔
        feval E (Arithmetic.push off (Arithmetic.push k (carryParams2965 A n x
          (cellBase2965 A P q n T) (controlsEnv2973 A (qSize2973 A P q)
            (headBase2973 A P q n) (A.succ T) h s)))) controlD2973))
    (htape:linkedTape2957 A P q b n T (A.add start k) x k W)
    (hblank:∀j p,ltP A A.zero j→ltP A j (num M 5)→leP A p T→
      pairAtI M W (cellAtI M q b n T (A.add start k) j p) A.zero):
    shapeI2997 M q b n T (A.add start k) W:=by
  have hnum(z:A.α):A.add z (num M 2)=A.succ (A.succ z):=by
    rw [show num M 2=A.succ (A.succ A.zero) by rw [numSucc2973 A P 1,numSucc2973 A P 0];rfl]
    change A.add z (A.succ (A.succ A.zero))=_
    rw [(C).addS,(C).addS,(C).add0]
  have hstate:ltP A s (qSize2973 A P q):=by
    rw [qSize2973,hnum]
    exact (lt_succ_le A C _ _).mpr hs
  have hin:ltP A h (A.add n (num M 2)):=by
    rw [hnum]
    exact (lt_succ_le A C _ _).mpr hh
  obtain ⟨hst,hinp,hhd⟩:=shiftedOneHot2989 A P q b n T x W h s start k hstate hin hk hctrl
  have hsc(z:A.α):sc M z=A.succ z:=add_one A C z
  have hstate' (a:A.α)(ha:leP A a (sc M q)):ltP A a (qSize2973 A P q):=by
    rw [hsc] at ha
    rw [qSize2973,hnum]
    exact (lt_succ_le A C _ _).mpr ha
  have hin' (a:A.α)(ha:leP A a (sc M n)):ltP A a (A.add n (num M 2)):=by
    rw [hsc] at ha
    rw [hnum]
    exact (lt_succ_le A C _ _).mpr ha
  refine ⟨⟨s,(hsc q).symm ▸ hs,fun j hj=>hst j (hstate' j hj)⟩,⟨h,(hsc n).symm ▸ hh,fun j hj=>hinp j (hin' j hj)⟩,?_⟩
  intro j _ hj
  have hj' : ltP A j (num M 5):=((le_lt_or_eq A C _ _).mp hj.1).resolve_right hj.2
  clear hj
  have hj:=hj'
  rcases zero_or_succ A C j with rfl|⟨l,rfl⟩
  · refine ⟨⟨A.succ k,shiftedHeadBound2989 A P start k hstart,(succ_le_lt A C _ _).mpr hk,?_⟩,fun p hp=>tapeZeroValid2997 A P q b n T x W _ k p hp htape⟩
    intro r hr
    rw [hhd _ _ hj hr]
    exact ⟨fun ha=>ha.elim And.right (fun h=>False.elim (lt_irrefl A C _ h.1)),fun he=>Or.inl ⟨rfl,he⟩⟩
  · have hj0:=succ_pos A C l
    refine ⟨⟨A.zero,zero_le A C _,zero_le A C _,?_⟩,fun p hp=>⟨A.zero,zero_le A C _,hblank _ p hj0 hj hp⟩⟩
    intro r hr
    rw [hhd _ _ hj hr]
    exact ⟨fun ha=>ha.elim (fun h=>False.elim ((C).noZero l h.1)) And.right,fun he=>Or.inr ⟨hj0,he⟩⟩

#print axioms tapeZeroValid2997
#print axioms shiftedShape2997
end ATG.PAResearch.L2781
