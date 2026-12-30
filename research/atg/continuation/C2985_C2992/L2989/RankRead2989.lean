import StaticNative2981
import ShortRead2989
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.NativeDynamic2957
open ATG.PaperII.Loader
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Split only the first actual rank formula conjunct, rank size <= len0.
-- The remainder is exactly the original bounded rank-bit formula.
def rankTail2989:Formula:=match rankFormula with
  | .and _ p=>p
  | _=>.falsum

theorem rankSplit2989:
    rankFormula=.and (le (mul (succ (succ (free 0))) (free 1)) (len 0) 0) rankTail2989:=rfl

theorem rankTailAllowed2989:formulaAllowed2981 (fun _=>False) rankTail2989:=by
  simp [rankTail2989,rankFormula,formulaAllowed2981,termAllowed2981,
    rankAddr,all,existsN,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,imp,
    PaperI.NativeFormula.not,iff,add,mul,zero,one,succ]

theorem fullCodeAllowed2989:formulaAllowed2981 (fun i=>i=0) (fullCodeFormula .decision):=by
  simp [fullCodeFormula,formulaAllowed2981,termAllowed2981,all,existsN,free,len,eq,le,lt,bit,
    PaperI.NativeFormula.and,imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,numeral,
    natTermAllowed2981,scans,tapes,fields]

-- q=66, b=7 are actual fixed native code metadata, not a new table.
theorem reservedQ2989:nativeCode.q=66:=rfl
theorem reservedB2989:width nativeCode.q=7:=by rw [reservedQ2989];decide
theorem width66_2989:width 66=7:=by decide
theorem rankArea2989:(nativeCode.q+2)*width nativeCode.q=476:=by rw [reservedQ2989];decide

-- Every rank-tail bit that is actually read is strictly inside the real
-- rank header (guards respected, including end index and pivot).
theorem rankTailRead2989:
    shortSafe2989 (fun _ j=>j<476) nativeStaticNums2981 (fun _=>nativeRankMarked2981) rankTail2989:=by
  simp [rankTail2989,rankFormula,shortSafe2989,rankAddr,all,existsN,iff,imp,lt,
    Eval,evalTerm,listModel,nativeStaticNums2981,free,eq,le,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,
    add,mul,zero,one,succ,numeral,eval_natTerm_expanded,push,reservedQ2989,reservedB2989,width66_2989,
    and_imp,Nat.lt_iff_le_and_ne]
  all_goals (repeat' (first | (intro) | apply And.intro | omega | exact True.intro))

-- Full static table only reads rank word at indices z*b+j with
-- z<=q+1 and j<b. Code word bits unrestricted because fixed embedding.
theorem fullCodeRead2989:
    shortSafe2989 (fun i j=>i=0∨j<476) nativeStaticNums2981 nativeStaticWords2981
      (fullCodeFormula .decision):=by
  simp [fullCodeFormula,shortSafe2989,all,existsN,iff,imp,lt,
    Eval,evalTerm,listModel,nativeStaticNums2981,free,eq,le,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,
    add,mul,zero,one,succ,numeral,eval_natTerm_expanded,push,reservedQ2989,reservedB2989,width66_2989,
    scans,tapes,fields,and_imp,Nat.lt_iff_le_and_ne]
  all_goals (repeat' (first | (intro) | apply And.intro | omega | exact True.intro))

-- Actual header bits in arbitrary nonstandard W suffice for the
-- historical static formula, with actual reserved code embedded.
include P in
theorem staticInPackedW2989(W:A.α)
    (hlen:leP A (num M 476) ((M).length W))
    (hbit:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true)):
    Eval M (fun i=>num M (nativeStaticNums2981 i))
      (fun j=>if j=0 then embedWord2973 A nativeWord else W) (staticFormula .decision):=by
  let ν:=fun i=>num M (nativeStaticNums2981 i)
  let σ:=fun j=>if j=0 then embedWord2973 A nativeWord else W
  have hrstd:Eval listModel nativeStaticNums2981 (fun _=>nativeRankMarked2981) rankFormula:=
    (rankFormula_exact ..).mpr ⟨rankRows nativeCode.q,nativeRankMarkedPrefix2981,rankRows_ok _⟩
  have htstd:Eval listModel nativeStaticNums2981 (fun _=>nativeRankMarked2981) rankTail2989:=by
    rw [rankSplit2989] at hrstd
    exact hrstd.2
  have hr:Eval M ν (fun _=>W) rankFormula:=by
    rw [rankSplit2989]
    constructor
    · change leP A (A.mul (A.add (A.add (num M nativeCode.q) (oneA A)) (oneA A))
        (num M (width nativeCode.q))) ((M).length W)
      rw [add_one A C,add_one A C,←numSucc2973 A P,←numSucc2973 A P,←numMul2981 A P,rankArea2989]
      exact hlen
    · exact (evalFiniteShort2989 A P (fun _=>False) (fun _=>nativeRankMarked2981)
        (fun _=>W) (fun _ h=>False.elim h) (fun _ j=>j<476) (fun _ j hj=>hbit j hj)
        nativeStaticNums2981 rankTail2989 rankTailAllowed2989 rankTailRead2989).mpr htstd
  have hcstd:Eval listModel nativeStaticNums2981 nativeStaticWords2981 (fullCodeFormula .decision):=
    standardStatic2981.2
  have hc:Eval M ν σ (fullCodeFormula .decision):=by
    apply (evalFiniteShort2989 A P (fun i=>i=0) nativeStaticWords2981 σ ?_
      (fun i j=>i=0∨j<476) ?_ nativeStaticNums2981 _ fullCodeAllowed2989 fullCodeRead2989).mpr hcstd
    · intro j hj;subst j
      change (M).length (embedWord2973 A nativeWord)=num M nativeWord.length
      have hmarked(raw:Bits):(M).length (embedWord2973 A (raw++[true]))=num M (raw++[true]).length:=by
        rw [embedMarkedLength2973 A P]
        simp only [List.length_append,List.length_singleton]
      exact hmarked _
    · intro i j ha
      by_cases hi:i=0
      · simp only [σ,nativeStaticWords2981,hi,if_true]
        exact embedWordBit2973 A P _ _
      · simp only [σ,nativeStaticWords2981,hi,if_false]
        exact hbit j (ha.resolve_left hi)
  change Eval M ν σ (staticFormula .decision)
  unfold staticFormula
  simp only [Eval,renameSformula_eval]
  exact ⟨hr,hc⟩

#print axioms rankSplit2989
#print axioms rankTailRead2989
#print axioms fullCodeRead2989
#print axioms staticInPackedW2989
end ATG.PAResearch.L2781
