import FiniteFormula2981
import PaperIIIGenericScanStep
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.NativeDynamic2957
open ATG.PaperII.Loader
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def nativeRankRaw2981:Bits:=rankWord nativeCode.q (width nativeCode.q) (rankRows nativeCode.q)
def nativeRankMarked2981:Bits:=nativeRankRaw2981++[true]

theorem nativeRankRawLen2981:
    nativeRankRaw2981.length=(nativeCode.q+2)*width nativeCode.q:=by
  unfold nativeRankRaw2981 rankWord
  rw [(listCodec (bitsCodec (width nativeCode.q)) (nativeCode.q+2)).encode_size _
      (rankWord_good (rankRows_ok nativeCode.q))]
  simp [listCodec_size,bitsCodec]

theorem nativeRankMarkedPrefix2981:
    rankPrefix nativeCode.q (width nativeCode.q) nativeRankMarked2981=some (rankRows nativeCode.q):=by
  unfold nativeRankMarked2981
  have hp:=ATGPaperIIIGenericScanStep.rankPrefix_rankWord nativeCode.q
  change rankPrefix nativeCode.q (width nativeCode.q) nativeRankRaw2981=some _ at hp
  unfold rankPrefix at hp ⊢
  rw [←nativeRankRawLen2981,List.take_append_of_le_length (by omega),List.take_length]
  rwa [←nativeRankRawLen2981,List.take_length] at hp

-- The actual static formula has no string equality; all finite marked
-- field lengths are allowed in its standalone code/rank verification.
theorem natTermAllowed2981(ok:Nat→Prop)(k:Nat):termAllowed2981 ok (natTerm k):=by
  induction k with
  | zero=>trivial
  | succ k ih=>exact ⟨ih,True.intro⟩

theorem staticAllowed2981(k:Kind):formulaAllowed2981 (fun _=>True) (staticFormula k):=by
  cases k <;> simp [staticFormula,rankFormula,fullCodeFormula,renameSformula,renameSterm,
    formulaAllowed2981,termAllowed2981,rankAddr,all,existsN,free,len,eq,le,lt,bit,
    PaperI.NativeFormula.and,imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,numeral,natTermAllowed2981,
    scans,tapes,fields]

def nativeStaticWords2981(i:Nat):Bits:=if i=0 then nativeWord else nativeRankMarked2981
def nativeStaticNums2981(i:Nat):Nat:=if i=0 then nativeCode.q else width nativeCode.q

theorem standardStatic2981:
    Eval listModel nativeStaticNums2981 nativeStaticWords2981 (staticFormula .decision):=by
  apply (staticFormula_exact .decision nativeCode.q (width nativeCode.q) nativeWord nativeRankMarked2981).mpr
  exact ⟨nativeCode,rankRows nativeCode.q,native_parses,rfl,nativeRankMarkedPrefix2981,rankRows_ok _⟩

-- Exact actual staticFormula acceptance in *every* genuine PA model
-- for the historical nativeCode word and its actual marked rank word.
include P in
theorem actualNativeStatic2981:
    Eval M (fun i=>num M (nativeStaticNums2981 i))
      (fun j=>embedWord2973 A (nativeStaticWords2981 j)) (staticFormula .decision):=by
  apply (evalFinite2981 A P (fun _=>True) nativeStaticWords2981
    (fun j=>embedWord2973 A (nativeStaticWords2981 j)) ?_ ?_
      nativeStaticNums2981 _ (staticAllowed2981 .decision)).mpr standardStatic2981
  · intro j _
    have hmarked(raw:Bits):(M).length (embedWord2973 A (raw++[true]))=num M (raw++[true]).length:=by
      rw [embedMarkedLength2973 A P]
      simp only [List.length_append,List.length_singleton]
    by_cases hj:j=0
    · subst j
      change (M).length (embedWord2973 A nativeWord)=num M nativeWord.length
      exact hmarked _
    · simp only [nativeStaticWords2981,hj,if_false,nativeRankMarked2981]
      exact hmarked _
  · intro i j
    exact embedWordBit2973 A P _ _

#print axioms nativeRankMarkedPrefix2981
#print axioms standardStatic2981
#print axioms actualNativeStatic2981
end ATG.PAResearch.L2781
