import Cost3458
import RawLiteralD3101
import GrammarBits3085
namespace ATG.PAResearch.L3458
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
noncomputable local instance : DecidableEq A.α := Classical.decEq _

noncomputable def tokenIp3458(t:A.α):A.α:=sc M (A.mul (N 3) t)

theorem tokenIpAdd3458(t d:A.α):
    tokenIp3458 A P (A.add t d)=tripleAt3434 A P (tokenIp3458 A P t) d:=by
  unfold tokenIp3458 tripleAt3434
  rw [mul_add A C,scEq3005 A P,scEq3005 A P,succ_add A C]
theorem tokenIpNext3458(t:A.α):
    tokenIp3458 A P (A.succ t)=next3_3442 A P (tokenIp3458 A P t):=by
  unfold tokenIp3458 next3_3442
  rw [tokenAdvance3085 A P]

include P in
theorem actualBody3458(n F p:A.α)(v:Bool)(hp:ltP A p n)(hbit:(M).bit p F↔v=true):
    inputSymbolI M n (sc M p) (N (if v then 2 else 1)) F:=by
  refine Or.inr (Or.inr ⟨p,lt_le A _ _ hp,(strictPA3085 A P _ _).mpr hp,rfl,?_⟩)
  cases v
  · exact Or.inl ⟨fun h=>Bool.noConfusion (hbit.mp h),(oneNum3370 A P).symm⟩
  · exact Or.inr ⟨hbit.mpr rfl,rfl⟩

-- Exact historical raw grammar token -> actual physical three input
-- symbols, with all interior room; independent of exterior position.
include P in
theorem rawToken3458(F m t:A.α)(code:Nat)(h:GlobalRawCode M F m t (nv M code)):
    RawToken3442 A P (A.mul (N 3) m) F (tokenIp3458 A P t)
      (if code=4∨code=5 then 2 else 1) (if code=2∨code=3 then 2 else 1) (if code=1∨code=3∨code=5 then 2 else 1):=by
  classical
  obtain ⟨hRoom,h0,h1,h2⟩:=rawTokenPhysical3085 A P F m t code h
  let p:=A.mul (N 3) t
  let n:=A.mul (N 3) m
  have hp1:ltP A (A.succ p) n:=lt_trans A C _ _ _ (lt_self_succ A C _) hRoom
  have hp0:ltP A p n:=lt_trans A C _ _ _ (lt_self_succ A C _) hp1
  have hBound:ltP A (A.succ (A.succ (A.succ p))) (A.succ n):=
    (lt_succ_le A C _ _).mpr ((succ_le_lt A C _ _).mpr hRoom)
  refine ⟨by simpa [tokenIp3458,scEq3005 A P] using hBound,?_,?_,?_⟩
  · have ha:=actualBody3458 A P n F p (decide (code=4∨code=5)) hp0 (by simpa using h0)
    simpa [tokenIp3458,decide_eq_true_eq] using ha
  · have ha:=actualBody3458 A P n F (A.succ p) (decide (code=2∨code=3)) hp1 (by simpa using h1)
    simpa [tokenIp3458,scEq3005 A P,decide_eq_true_eq] using ha
  · have ha:=actualBody3458 A P n F (A.succ (A.succ p)) (decide (code=1∨code=3∨code=5)) hRoom (by simpa using h2)
    simpa [tokenIp3458,scEq3005 A P,decide_eq_true_eq] using ha

-- One literal's complete raw physical token data, extracted from the
-- actual old grammar and the actual marked input stream.
include P in
theorem literalRaw3458(F m start L i v pol:A.α)
    (h:RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) i v pol):
    let n:=A.mul (N 3) m
    let ip:=tokenIp3458 A P (A.add start i)
    let tail:=next3_3442 A P (next3_3442 A P ip)
    RawToken3442 A P n F ip 1 2 (if pol=(M).one then 1 else 2)∧
    RawToken3442 A P n F (next3_3442 A P ip) 2 1 1∧
    RawStrokeRun3434 A P n tail F v∧
    RawToken3442 A P n F (tripleAt3434 A P tail v) 2 1 2:=by
  classical
  let t:=A.add start i
  let ip:=tokenIp3458 A P t
  let tail:=next3_3442 A P (next3_3442 A P ip)
  let n:=A.mul (N 3) m
  have hTail:tail=tokenIp3458 A P (A.succ (A.succ t)):=by
    unfold tail ip
    rw [tokenIpNext3458 A P,tokenIpNext3458 A P]
  have hFirst:tokenIp3458 A P (A.add start (A.add i (M).one))=next3_3442 A P ip:=by
    rw [←add_assoc A C]
    change tokenIp3458 A P (A.add t (M).one)=_
    rw [show A.add t (M).one=A.succ t from scEq3005 A P t,tokenIpNext3458 A P]
  refine ⟨?_,?_,?_,?_⟩
  · rcases h.1 with ⟨hp,hcode⟩|⟨hp,hcode⟩
    · have hpn:pol≠(M).one:=by rw [hp];exact Ne.symm ((C).noZero A.zero)
      simpa [hpn] using rawToken3458 A P F m t 3 hcode.2
    · simpa [hp] using rawToken3458 A P F m t 2 hcode.2
  · have hO:leP A (M).one (sc M v):=by
      rw [scEq3005 A P,show (M).one=A.succ A.zero from (oneNum3370 A P).trans (numSucc2973 A P 0)]
      exact (succ_le_lt A C _ _).mpr (succ_pos A C _)
    have hcode:=h.2.2 (M).one (le_refl A C _) hO
    have hr:=rawToken3458 A P F m (A.add start (A.add i (M).one)) 4 hcode.2
    rw [hFirst] at hr;exact hr
  · intro k hk
    let off:=A.succ (A.succ k)
    have hlo:leP A (M).one off:=by
      rw [show (M).one=A.succ A.zero from (oneNum3370 A P).trans (numSucc2973 A P 0)]
      exact (succ_le_lt A C _ _).mpr (succ_pos A C _)
    have hhi:leP A off (sc M v):=by
      rw [scEq3005 A P]
      exact (succ_le_lt A C _ _).mpr ((lt_succ_le A C _ _).mpr ((succ_le_lt A C _ _).mpr hk))
    have hc:=h.2.2 off hlo hhi
    have hr:=rawToken3458 A P F m (A.add start (A.add i off)) 4 hc.2
    have he:A.add start (A.add i off)=A.add (A.succ (A.succ t)) k:=by
      rw [←add_assoc A C]
      change A.add t (A.succ (A.succ k))=_
      rw [(C).addS,(C).addS,succ_add A C,succ_add A C]
    rw [he,tokenIpAdd3458 A P,←hTail] at hr
    exact ⟨hr.2.1,hr.2.2.1,hr.2.2.2⟩
  · have he:A.add start (A.add i (A.add v (nv M 2)))=A.add (A.succ (A.succ t)) v:=by
      rw [←add_assoc A C,numNV3085 A P,numSucc2973 A P 1,numSucc2973 A P 0,show N 0=A.zero from rfl]
      simp only [(C).addS,(C).add0,succ_add A C];rfl
    have hr:=rawToken3458 A P F m (A.add start (A.add i (A.add v (nv M 2)))) 5 h.2.1.2
    rw [he,tokenIpAdd3458 A P,←hTail] at hr;exact hr

#print axioms tokenIpAdd3458
#print axioms tokenIpNext3458
#print axioms actualBody3458
#print axioms rawToken3458
#print axioms literalRaw3458
end ATG.PAResearch.L3458
