import SearchPrefix3399
import SearchStep3379
namespace ATG.PAResearch.D3412
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open Arithmetic (feval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def LiveAt3412(q b n T W i:A.α):Prop:=
  ¬(M).bit (sStateAt M q b n T i q) W∧¬(M).bit (sStateAt M q b n T i (sc M q)) W

def noEarlierFormula3412:Formula:=
  (all (free 4) fun i=>imp (lt i (free 4))
    (PaperI.NativeFormula.and (PaperI.NativeFormula.not (bit (dynState .search i dynQ) 1))
      (PaperI.NativeFormula.not (bit (dynState .search i (succ dynQ)) 1)))) 0
def noEarlierD3412:DFormula:=trueChecker3157 noEarlierFormula3412 prefixNMap3253 prefixSMap3253

include P in
theorem noEarlierExact3412(q b n T e W F k:A.α):
    feval E (Arithmetic.push W (prefixEnv3253 A k q b n T e F)) noEarlierD3412↔
    ∀i,ltP A i k→LiveAt3412 A P q b n T W i:=by
  unfold noEarlierD3412
  rw [trueCheckerExact3157 A P]
  have hn:Arithmetic.envT E (Arithmetic.push W (prefixEnv3253 A k q b n T e F)) prefixNMap3253=
      stepEnvI M q b n T k A.zero:=by funext j;rcases j with _|_|_|_|_|j<;>rfl
  have hs:Arithmetic.envT E (Arithmetic.push W (prefixEnv3253 A k q b n T e F)) prefixSMap3253=
      stringsI M e W F:=by funext j;rcases j with _|_|j<;>rfl
  rw [hn,hs]
  change (∀i,leP A i k→ltI M i k→LiveAt3412 A P q b n T W i)↔_
  constructor
  · intro h i hi
    exact h i (lt_le A _ _ hi) ((strictPA3085 A P _ _).mpr hi)
  · intro h i _ hi
    exact h i ((strictPA3085 A P _ _).mp hi)

include P in
theorem leastFlag3412(q b n T e W F:A.α):
    (∀i,leP A i T→LiveAt3412 A P q b n T W i)∨
    ∃z,leP A z T∧¬LiveAt3412 A P q b n T W z∧∀i,ltP A i z→LiveAt3412 A P q b n T W i:=by
  classical
  by_cases hf:∀i,leP A i T→LiveAt3412 A P q b n T W i
  · exact Or.inl hf
  · apply Or.inr
    push_neg at hf
    obtain ⟨i,hi,hn⟩:=hf
    have h:∃z,¬LiveAt3412 A P q b n T W z∧∀j,ltP A j z→LiveAt3412 A P q b n T W j:=by
      by_contra hno
      -- Free induction variable k, others fixed, with W represented as parameter.
      let f:=substF (fun j=>if j=0 then .var 1 else if j=1 then .var 0 else .var j) noEarlierD3412
      let ρ:=Arithmetic.push W (fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then e else F)
      have eq(k:A.α):feval E (Arithmetic.push k ρ) f↔∀j,ltP A j k→LiveAt3412 A P q b n T W j:=by
        unfold f
        rw [Arithmetic.substF_eval]
        have hm:Arithmetic.envT E (Arithmetic.push k ρ) (fun j=>if j=0 then .var 1 else if j=1 then .var 0 else .var j)=
            Arithmetic.push W (prefixEnv3253 A k q b n T e F):=by
          funext j;rcases j with _|_|_|_|_|_|_|j<;>rfl
        rw [hm]
        exact noEarlierExact3412 A P q b n T e W F k
      have hb:feval E (Arithmetic.push A.zero ρ) f:=(eq _).mpr (fun j hj=>False.elim (not_lt_zero A C _ hj))
      have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) f):feval E (Arithmetic.push (A.succ k) ρ) f:=by
        apply (eq _).mpr
        intro j hj
        rcases (lt_succ_cases A C _ _).mp hj with hj'|he
        · exact (eq _).mp hk j hj'
        · subst j
          by_contra hn'
          exact hno ⟨k,hn',(eq _).mp hk⟩
      have hh:=expanded_induction A C f ρ hb hs (A.succ i)
      exact hn ((eq _).mp hh i (lt_self_succ A C _))
    obtain ⟨z,hz,hno⟩:=h
    exact ⟨z,le_trans A C _ _ _ (not_lt_le A C _ _ (fun h=>hn (hno i h))) hi,hz,hno⟩
#print axioms noEarlierExact3412
#print axioms leastFlag3412
include P in
theorem searchInitialLive3412(q b n T e U F:A.α)(hGood:SearchPrefix3399 A P q b n T T e U F):
    LiveAt3412 A P q b n T U A.zero:=by
  have hq:leP A (oneA A) q:=hGood.static.2.1
  have hqpos:ltP A A.zero q:=lt_le_trans A C _ _ _ (succ_pos A C A.zero) hq
  have hs:leP A q (sc M q):=by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
  obtain ⟨s,hsl,hsb⟩:=(hGood.shape A.zero (zero_le A C _)).1
  have hinit:(M).bit (sStateAt M q b n T A.zero A.zero) U:=hGood.init.1
  have hz:s=A.zero:=((hsb A.zero (zero_le A C _)).mp hinit).symm
  refine ⟨fun h=>?_,fun h=>?_⟩
  · exact ((strictPA3085 A P _ _).mpr hqpos).2 (((hsb q hs).mp h).trans hz).symm
  · have he:=((hsb (sc M q) (le_refl A C _)).mp h).trans hz
    rw [scEq3005 A P] at he
    exact pos_ne_zero A C _ (succ_pos A C q) he

include P in
theorem searchFirstFlag3412(q b n T e U F:A.α)(hGood:SearchPrefix3399 A P q b n T T e U F):
    (∀i,leP A i T→LiveAt3412 A P q b n T U i)∨
    ∃(z:A.α) (v:Bool),ltP A A.zero z∧leP A z T∧
      (∀i,ltP A i z→LiveAt3412 A P q b n T U i)∧
      (M).bit (sStateAt M q b n T z (if v then q else sc M q)) U:=by
  classical
  rcases leastFlag3412 A P q b n T e U F with hall|⟨z,hz,hterm,hlive⟩
  · exact Or.inl hall
  · have hpos:ltP A A.zero z:=by
      apply (strictPA3085 A P _ _).mp
      exact ⟨zero_le A C _,fun he=>hterm (he ▸ searchInitialLive3412 A P q b n T e U F hGood)⟩
    unfold LiveAt3412 at hterm
    have hcases:(M).bit (sStateAt M q b n T z q) U∨(M).bit (sStateAt M q b n T z (sc M q)) U:=by tauto
    rcases hcases with hyes|hno
    · exact Or.inr ⟨z,true,hpos,hz,hlive,hyes⟩
    · exact Or.inr ⟨z,false,hpos,hz,hlive,hno⟩

#print axioms searchInitialLive3412
#print axioms searchFirstFlag3412
end ATG.PAResearch.D3412
