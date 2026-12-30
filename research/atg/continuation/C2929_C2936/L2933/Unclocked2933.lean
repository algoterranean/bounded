import NativeWindowPA2925
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open Arithmetic (feval beta)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "I" => expanded_induction A C

-- Actual beta history, internal exponent (not external Nat).
-- Free [i,D,a,c]: i<=D -> i+1<=beta(a,c,i).
def rowLower2933:DFormula:=
  .imp (dle (.var 0) (.var 1))
    (.ex (dand (dbeta (.var 3) (.var 4) (.var 1) (.var 0))
                 (dle (.succ (.var 1)) (.var 0))))
def rowEnv2933(D a c:A.α):A.Env
  | 0=>D
  | 1=>a
  | _=>c
include P in
theorem rowLowerExact2933(i D a c:A.α):
    feval E (Arithmetic.push i (rowEnv2933 A D a c)) rowLower2933 ↔
      (leP A i D→leP A (A.succ i) (beta E a c i)):=by
  unfold rowLower2933
  change (feval E _ (dle _ _)→∃x,feval E (Arithmetic.push x (Arithmetic.push i (rowEnv2933 A D a c))) (dand _ _))↔_
  rw [Arithmetic.dle_eval E H]
  constructor
  · intro h hi
    obtain ⟨x,hx⟩:=h hi
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H] at hx
    have he:x=beta E a c i:=hx.1
    exact he ▸ hx.2
  · intro h hi
    refine ⟨beta E a c i,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H]
    exact ⟨rfl,h hi⟩

include P in
theorem powerLower2933(b D a c i:A.α)(hb:leP A (twoA A) b)
    (hs:PowSeq A P b D a c)(hi:leP A i D):
    leP A (A.succ i) (beta E a c i):=by
  let ρ:=rowEnv2933 A D a c
  have h0:feval E (Arithmetic.push A.zero ρ) rowLower2933:=by
    apply (rowLowerExact2933 A P _ _ _ _).mpr
    intro _
    rw [hs.1]
    exact le_refl A C _
  have hstep(k:A.α)(hk:feval E (Arithmetic.push k ρ) rowLower2933):
      feval E (Arithmetic.push (A.succ k) ρ) rowLower2933:=by
    apply (rowLowerExact2933 A P _ _ _ _).mpr
    intro hsD
    have hkD:ltP A k D:=(succ_le_lt A C _ _).mp hsD
    have hprev:= (rowLowerExact2933 A P _ _ _ _).mp hk (lt_le A _ _ hkD)
    let x:=beta E a c k
    have hx:leP A (oneA A) x:=le_trans A C _ _ _
      ((succ_le_lt A C _ _).mpr (succ_pos A C k)) hprev
    have hxplus:leP A (A.succ x) (A.mul b x):=by
      have h1:=add_mono_left A C _ _ x hx
      rw [add_one A C] at h1
      have h2:=mul_mono_left A C _ _ x hb
      rw [mul_comm A C x (twoA A),two_mul A C,mul_comm A C x b] at h2
      exact le_trans A C _ _ _ h1 h2
    have hsucc:leP A (A.succ (A.succ k)) (A.succ x):=by
      obtain ⟨r,hr⟩:=hprev
      exact ⟨r,by rw [succ_add A C,hr]⟩
    rw [hs.2 k hkD]
    exact le_trans A C _ _ _ hsucc hxplus
  exact (rowLowerExact2933 A P _ _ _ _).mp (I rowLower2933 ρ h0 hstep i) hi

include P in
theorem powerGraphLower2933(b d y:A.α)(hb:leP A (twoA A) b)
    (h:PowGraph A P b d y):leP A (A.succ d) y:=by
  obtain ⟨a,c,hr,rfl⟩:=h
  exact powerLower2933 A P b d a c d hb hr (le_refl A C _)

-- Exactly the original physical firstRecord, before adding degree/clock.
def UnclockedTerminal2933(v:Bool)(e z:A.α):Prop:=
  ∃t q b n Z:A.α,Eval M (terminalNums M q b n t) (terminalStrings M e z Z)
    (PaperI.TerminalFormula.firstRecord v)

include P in
theorem unclockedToClocked2933(v:Bool)(e z:A.α)(h:UnclockedTerminal2933 A P v e z):
    ∃d,leP A (oneA A) d∧NumericTerminal A P v e z d:=by
  obtain ⟨t,q,b,n,Z,hrec⟩:=h
  let B:=A.add n (twoA A)
  obtain ⟨Y,hY,_⟩:=pow_graph_total_unique A P B t
  have hbase:leP A (twoA A) B:=add_ge_right A C _ _
  have ht:leP A t Y:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C t))
      (powerGraphLower2933 A P B t Y hbase hY)
  refine ⟨t,actual_record_pos A P v e z t q b n Z hrec,?_⟩
  rw [numeric_terminal_exact A P,actual_terminal_iff_power A P]
  exact ⟨t,q,b,n,Z,hrec,Y,hY,ht⟩

include P in
theorem clockedToUnclocked2933(v:Bool)(e z d:A.α)
    (h:NumericTerminal A P v e z d):UnclockedTerminal2933 A P v e z:=by
  obtain ⟨t,q,b,n,Z,W,hr,_⟩:=(numeric_terminal_exact A P _ _ _ _).mp h
  exact ⟨t,q,b,n,Z,hr⟩

include P in
theorem correctUnclockedIff2933(e z:A.α):
    (∃d,leP A (oneA A) d∧¬NumericBad A P e d z) ↔
      (Check A P markCheckD (fun _=>z)→
      (UnclockedTerminal2933 A P true e z∧NumericSat A P z)∨
      (UnclockedTerminal2933 A P false e z∧¬NumericSat A P z)):=by
  constructor
  · rintro ⟨d,_,h⟩ hm
    have hg:(NumericTerminal A P true e z d∧NumericSat A P z)∨
      (NumericTerminal A P false e z d∧¬NumericSat A P z):=
      Classical.byContradiction (fun hn=>h ⟨hm,hn⟩)
    rcases hg with ⟨ht,hv⟩|⟨ht,hv⟩
    · exact Or.inl ⟨clockedToUnclocked2933 A P _ _ _ _ ht,hv⟩
    · exact Or.inr ⟨clockedToUnclocked2933 A P _ _ _ _ ht,hv⟩
  · intro h
    by_cases hm:Check A P markCheckD (fun _=>z)
    · rcases h hm with ⟨ht,hv⟩|⟨ht,hv⟩
      · obtain ⟨d,hd,hc⟩:=unclockedToClocked2933 A P _ _ _ ht
        exact ⟨d,hd,fun hn=>hn.2 (Or.inl ⟨hc,hv⟩)⟩
      · obtain ⟨d,hd,hc⟩:=unclockedToClocked2933 A P _ _ _ ht
        exact ⟨d,hd,fun hn=>hn.2 (Or.inr ⟨hc,hv⟩)⟩
    · exact ⟨oneA A,le_refl A C _,fun hn=>hm hn.1⟩

#print axioms rowLowerExact2933
#print axioms powerLower2933
#print axioms powerGraphLower2933
#print axioms unclockedToClocked2933
#print axioms clockedToUnclocked2933
#print axioms correctUnclockedIff2933
end ATG.PAResearch.L2781
