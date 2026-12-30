import LiteralGrid3077
import SignEndFrames3077
import StrokeStep3069
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord
local notation "s3" => fun z=>sc M (sc M (sc M z))

-- Frame at start of a stroke, including the boundary N where terminator begins.
include P in
theorem strokeBaseFrame3077(n T x row j a W k:A.α)(sat pos val:Bool)
    (f:LiteralFrames3077 A P n T x row j a W sat pos val)(hk:leP A k (A.succ a)):
    RowFrame3021 A P q b n T x W (A.add (s3 row) (A.mul (num M 3) k))
      (A.succ (A.add (s3 j) (A.mul (num M 3) k))) (num M (base (literalMode3077 sat pos))) k A.zero:=by
  rcases (le_lt_or_eq A C _ _).mp hk with hl|he
  · have hr0:ltP A A.zero (num M 3):=by rw [numSucc2973 A P 2];exact succ_pos A C _
    have ff:=f.strokes k A.zero hl hr0 0 (by decide) rfl
    rw [threeBase3069 A P,succ_add A C] at ff
    exact ff
  · subst k;exact f.end0

include P in
theorem literalStroke3077(n T x row j a W F k:A.α)(sat pos val:Bool)
    (f:LiteralFrames3077 A P n T x row j a W sat pos val)(hk:ltP A k (A.succ a))
    (hn:leP A n T)(hj:ltP A (A.succ (A.succ (A.add (s3 j) (A.mul (num M 3) k)))) n)
    (hp:leP A (A.succ k) T)
    (hb0:(M).bit (A.add (s3 j) (A.mul (num M 3) k)) F)
    (hb1:¬(M).bit (A.succ (A.add (s3 j) (A.mul (num M 3) k))) F)
    (hb2:¬(M).bit (A.succ (A.succ (A.add (s3 j) (A.mul (num M 3) k)))) F)
    (hrank:∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true)):
    let r:=A.add (s3 row) (A.mul (num M 3) k)
    Eval M (stepEnvI M q b n T r A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
    Eval M (stepEnvI M q b n T (sc M r) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
    Eval M (stepEnvI M q b n T (sc M (sc M r)) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0):=by
  dsimp only
  let S:=s3 row
  let J:=s3 j
  let r:=A.add S (A.mul (num M 3) k)
  let jj:=A.add J (A.mul (num M 3) k)
  let m:=literalMode3077 sat pos
  have hr1:ltP A (num M 1) (num M 3):=by rw [numSucc2973 A P 2];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 1 2 (by decide))
  have hr2:ltP A (num M 2) (num M 3):=by rw [numSucc2973 A P 2];exact lt_self_succ A C _
  have f0:=strokeBaseFrame3077 A P n T x row j a W k sat pos val f (lt_le A _ _ hk)
  have f1:=f.strokes k (num M 1) hk hr1 1 (by decide) rfl
  have f2:=f.strokes k (num M 2) hk hr2 2 (by decide) rfl
  have f3:=strokeBaseFrame3077 A P n T x row j a W (A.succ k) sat pos val f ((succ_le_lt A C _ _).mpr hk)
  have e0:strokeIndex3069 A P k A.zero=A.mul (num M 3) k:=threeBase3069 A P k
  have e1:A.add S (strokeIndex3069 A P k (num M 1))=sc M r:=by
    rw [←phaseSucc3069 A P k 0]
    change A.add S (A.succ (strokeIndex3069 A P k A.zero))=sc M r
    rw [e0,scEq3005 A P,(C).addS]
  have e2:A.add S (strokeIndex3069 A P k (num M 2))=sc M (sc M r):=by
    rw [←phaseSucc3069 A P k 1,(C).addS,←scEq3005 A P,e1]
  have e3:A.add S (A.mul (num M 3) (A.succ k))=sc M (sc M (sc M r)):=by
    rw [←threeBase3069 A P (A.succ k),←phaseNext3069 A P,(C).addS,←scEq3005 A P,e2]
  have hi0:A.add (A.succ J) (strokeIndex3069 A P k A.zero)=A.succ jj:=by rw [e0,succ_add A C]
  have hi1:A.add (A.succ J) (strokeIndex3069 A P k (num M 1))=A.succ (A.succ jj):=by
    rw [←phaseSucc3069 A P k 0,(C).addS]
    change A.succ (A.add (A.succ J) (strokeIndex3069 A P k A.zero))=_
    rw [hi0]
  have hi2:A.add (A.succ J) (strokeIndex3069 A P k (num M 2))=A.succ (A.succ (A.succ jj)):=by
    rw [←phaseSucc3069 A P k 1,(C).addS,hi1]
  have hi3:A.succ (A.add J (A.mul (num M 3) (A.succ k)))=A.succ (A.succ (A.succ (A.succ jj))):=by
    rw [←succ_add A C,←threeBase3069 A P (A.succ k),←phaseNext3069 A P,(C).addS,hi2]
  change RowFrame3021 A P q b n T x W (A.add S (strokeIndex3069 A P k (num M 1))) _ _ _ _ at f1
  change RowFrame3021 A P q b n T x W (A.add S (strokeIndex3069 A P k (num M 2))) _ _ _ _ at f2
  rw [e1,hi1] at f1
  rw [e2,hi2] at f2
  change RowFrame3021 A P q b n T x W (A.add S (A.mul (num M 3) (A.succ k))) _ _ _ _ at f3
  rw [e3,hi3] at f3
  exact oneStroke3069 A P n T x r jj k W F m (by cases sat <;> cases pos <;> decide)
    (by cases sat <;> cases pos <;> decide) hn hj hp hb0 hb1 hb2 hrank f0 f1 f2 f3

#print axioms strokeBaseFrame3077
#print axioms literalStroke3077
end ATG.PAResearch.L2781
