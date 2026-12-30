import LiteralSteps3077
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

def ThreeSteps3077(n T row W F:A.α):Prop:=
    Eval M (stepEnvI M q b n T row A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
    Eval M (stepEnvI M q b n T (sc M row) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)∧
    Eval M (stepEnvI M q b n T (sc M (sc M row)) A.zero) (stringsI M codeW W F) (dynStep .decision (free 4) 0)

-- Actual single packed W for arbitrary PA-model unary name a, with
-- all local dynamic transitions in the native code. The raw literal
-- spelling is a hypothesis on F, not a replacement syntax.
include P in
theorem literalRun3077(n T x row j a F:A.α)(sat pos val:Bool)
    (hn:leP A n T)(ha:ltP A a n)
    (hfinal:leP A (A.add (s3 (A.add (s3 row) (A.mul (num M 3) (A.succ a)))) (A.succ a)) T)
    (hsr:ltP A (A.succ (A.succ j)) n)
    (hs0:¬(M).bit j F)(hs1:(M).bit (A.succ j) F)
    (hs2:dataBit3037 A P F (A.succ (A.succ j)) (signBit3077 pos))
    (hstr:∀k,ltP A k (A.succ a)→
      let u:=A.add (s3 j) (A.mul (num M 3) k)
      ltP A (A.succ (A.succ u)) n∧(M).bit u F∧¬(M).bit (A.succ u) F∧¬(M).bit (A.succ (A.succ u)) F)
    (her:ltP A (A.succ (A.succ (A.add (s3 j) (A.mul (num M 3) (A.succ a))))) n)
    (he0:(M).bit (A.add (s3 j) (A.mul (num M 3) (A.succ a))) F)
    (he1:¬(M).bit (A.succ (A.add (s3 j) (A.mul (num M 3) (A.succ a)))) F)
    (he2:(M).bit (A.succ (A.succ (A.add (s3 j) (A.mul (num M 3) (A.succ a))))) F)
    (hv:((M).bit a x↔val=true)):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      LiteralFrames3077 A P n T x row j a W sat pos val∧
      ThreeSteps3077 A P n T row W F∧
      (∀k,ltP A k (A.succ a)→ThreeSteps3077 A P n T (A.add (s3 row) (A.mul (num M 3) k)) W F)∧
      ThreeSteps3077 A P n T (A.add (s3 row) (A.mul (num M 3) (A.succ a))) W F∧
      (∀k,leP A k a→Eval M (stepEnvI M q b n T (A.add (s3 (A.add (s3 row) (A.mul (num M 3) (A.succ a)))) k) A.zero)
        (stringsI M codeW W F) (dynStep .decision (free 4) 0)):=by
  let N:=A.succ a
  let S:=s3 row
  let J:=s3 j
  let E:=A.add S (A.mul (num M 3) N)
  let K:=A.add J (A.mul (num M 3) N)
  let R:=s3 E
  let H:=A.succ (s3 K)
  let out:=sat || (val==pos)
  obtain ⟨W,hstatic,hrank,f⟩:=literalGrid3077 A P n T x row j a sat pos val hfinal
  have fsign3:=strokeBaseFrame3077 A P n T x row j a W A.zero sat pos val f (zero_le A C _)
  rw [(C).mul0,(C).add0,(C).add0] at fsign3
  have fend3:=f.rewind A.zero a (zero_add A C _)
  rw [(C).add0] at fend3
  have hhead:leP A H (A.succ n):=by
    have hp:=headThree3077 A P K n her
    change leP A (A.succ (s3 K)) (A.succ n)
    simp only [scEq3005 A P]
    exact hp
  have had:leP A a n:=lt_le A _ _ ha
  have hsN:leP A N T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr ha) hn
  refine ⟨W,hstatic,f,?_,?_,?_,?_⟩
  · exact signFramesStep3077 A P n T x row j W F sat pos hn hsr hs0 hs1 hs2 hrank f.sign0 f.sign1 f.sign2
      (by simpa only [scEq3005 A P] using fsign3)
  · intro k hk
    obtain ⟨hj,hb0,hb1,hb2⟩:=hstr k hk
    have hp:leP A (A.succ k) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hk) hsN
    exact literalStroke3077 A P n T x row j a W F k sat pos val f hk hn hj hp hb0 hb1 hb2 hrank
  · exact endFramesStep3077 A P n T x E K a W F sat pos val hn her ha he0 he1 he2 hv hrank f.end0 f.end1 f.end2
      (by simpa only [E,K,S,J,N,scEq3005 A P] using fend3)
  · intro k hk
    rcases (le_lt_or_eq A C _ _).mp hk with hlt|he
    · obtain ⟨p,hkp⟩:=hlt
      have he':A.add (A.succ k) p=a:=by rw [succ_add A C,←(C).addS];exact hkp
      have hp:ltP A p n:=lt_le_trans A C _ _ _ ((succ_le_lt A C _ _).mp (hkp ▸ add_ge_right A C k (A.succ p))) had
      have hpT:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp) hn
      have r0:=f.rewind k (A.succ p) hkp
      have r1:=f.rewind (A.succ k) p he'
      have r1':RowFrame3021 A P q b n T x W (sc M (A.add R k)) H (num M (if out then 8 else 7)) p A.zero:=by
        rw [shiftedSucc2989 A P];exact r1
      exact literalRewindLeft3077 A P n T x H (A.add R k) p W F out hn hhead hp hpT hrank r0 r1'
    · subst k
      have r0:=f.rewind a A.zero ((C).add0 a)
      have r1:RowFrame3021 A P q b n T x W (sc M (A.add R a)) H (num M (if out then 31 else 24)) A.zero A.zero:=by
        rw [shiftedSucc2989 A P]
        exact (show base (clauseMode3077 out)=(if out then 31 else 24) by cases out <;> rfl) ▸ f.finish
      exact literalRewindExit3077 A P n T x H (A.add R a) W F out hn hhead hrank r0 r1

#print axioms literalRun3077
end ATG.PAResearch.L2781
