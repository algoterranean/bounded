import SigmaMajorant2629
namespace ATG.PAResearch.L2629
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589 ATG.PAResearch.L2597 ATG.PAResearch.L2613 ATG.PAResearch.L2621
open Arithmetic (feval push teval)
set_option maxHeartbeats 1500000

def shiftK (n:Nat):TS
  | 0=>.var 0
  | _=>.add (.var 1) (numT n)

theorem shiftK_env (M:Arithmetic) (n:Nat) (B K:M.α):
    Arithmetic.envT M (windowEnv M B K) (shiftK n)=
      windowEnv M B (M.add K (teval M (windowEnv M B K) (numT n))):=by
  funext i;cases i <;> rfl

theorem numT_constant (M:Arithmetic) (ρ η:M.Env) (n:Nat):
    teval M ρ (numT n)=teval M η (numT n):=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg M.succ ih

theorem shifted_total {f:DFormula} (n:Nat) (ht:ModelTotal f):ModelTotal (substF (shiftK n) f):=by
  intro M PM K
  let K':=M.add K (teval M (fun _=>M.zero) (numT n))
  have he (B:M.α):feval M (windowEnv M B K) (substF (shiftK n) f)↔feval M (windowEnv M B K') f:=by
    rw [Arithmetic.substF_eval,shiftK_env,numT_constant M (windowEnv M B K) (fun _=>M.zero)]
  obtain ⟨B,hB,hU⟩:=ht M PM K'
  exact ⟨B,(he B).mpr hB,fun w hw=>hU w ((he w).mp hw)⟩

theorem numT_standard (ρ:Nat→Nat) (n:Nat):teval StandardNat ρ (numT n)=n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg Nat.succ ih

theorem covers_standard_down (K K' B:Nat) (hle:K≤K')
    (hc:Covers StandardNat StandardNat_PA K' B):Covers StandardNat StandardNat_PA K B:=by
  unfold Covers at *
  simp only [std_lt] at *
  intro e d he hd hp
  exact hc e d (by omega) (by omega) hp

theorem covers_standard_up (K B B':Nat) (hle:B≤B')
    (hc:Covers StandardNat StandardNat_PA K B):Covers StandardNat StandardNat_PA K B':=by
  unfold Covers at *
  simp only [std_lt] at *
  intro e d he hd hp
  obtain ⟨z,hz,hbad⟩:=hc e d he hd hp
  exact ⟨z,by omega,hbad⟩

-- For a genuine least-window value L, escaping B is exactly B<L.
theorem standard_escape_iff_lt_least (K B L:Nat)
    (hl:feval StandardNat (windowEnv StandardNat L K) leastWindowD):
    ¬Covers StandardNat StandardNat_PA K B ↔ B<L :=by
  classical
  obtain ⟨hc,hmin⟩:=(leastWindow_eval StandardNat StandardNat_PA L K).mp hl
  constructor
  · intro hn
    by_contra hnot
    exact hn (covers_standard_up K L B (by omega) hc)
  · intro hlt
    exact hmin B ((std_lt B L).mpr hlt)

-- Eventual majorization is no weaker than global majorization:
-- shift the actual numeric input, preserving PA-provable totality and
-- Sigma1 certificates, then shrink the demanded finite roster.
theorem eventual_majorant_global {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f) (ht:ModelTotal f)
    (N:Nat) (h:∀K B:Nat,N≤K→feval StandardNat (windowEnv StandardNat B K) f→Covers StandardNat StandardNat_PA K B):
    SigmaMajorant:=by
  refine ⟨substF (shiftK N) f,⟨sigma_subst _ s⟩,shifted_total N ht,?_⟩
  intro K B hg
  rw [Arithmetic.substF_eval,shiftK_env,numT_standard] at hg
  change feval StandardNat (windowEnv StandardNat B (K+N)) f at hg
  exact covers_standard_down K (K+N) B (by omega) (h _ _ (by omega) hg)

theorem noSigmaMajorant_iff_unbounded_escape :
    ¬SigmaMajorant↔∀f:DFormula,Nonempty (ATG.PAResearch.L2621.Sigma f)→ModelTotal f→∀N:Nat,
      ∃K B:Nat,N≤K∧feval StandardNat (windowEnv StandardNat B K) f∧¬Covers StandardNat StandardNat_PA K B:=by
  classical
  constructor
  · intro hn f ⟨s⟩ ht N
    by_contra he
    apply hn
    apply eventual_majorant_global s ht N
    intro K B hk hg
    by_contra hc
    exact he ⟨K,B,hk,hg,hc⟩
  · rintro h ⟨f,hs,ht,hstd⟩
    obtain ⟨K,B,_,hg,hc⟩:=h f hs ht 0
    exact hc (hstd K B hg)

theorem purePi1_positive_iff_unbounded_sigma_escape :
    (∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec) ↔
      ∀f:DFormula,Nonempty (ATG.PAResearch.L2621.Sigma f)→ModelTotal f→∀N:Nat,
       ∃K B:Nat,N≤K∧feval StandardNat (windowEnv StandardNat B K) f∧
        ¬Covers StandardNat StandardNat_PA K B :=
  purePi1_positive_iff_no_sigma_majorant.trans noSigmaMajorant_iff_unbounded_escape

theorem purePi1_positive_iff_least_outruns (hneg:¬PNP.Complexity.PeqNP):
    (∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec) ↔
      ∀f:DFormula,Nonempty (ATG.PAResearch.L2621.Sigma f)→ModelTotal f→∀N:Nat,
       ∃K B L:Nat,N≤K∧feval StandardNat (windowEnv StandardNat B K) f∧
        feval StandardNat (windowEnv StandardNat L K) leastWindowD∧B<L :=by
  have hn:¬feval StandardNat (fun _=>(0:Nat)) PA_TDec:=
    fun hp=>hneg ((standard_named_PeqNP _).mp hp)
  have ht:∀K,∃L,feval StandardNat (windowEnv StandardNat L K) leastWindowD∧
      ∀w,feval StandardNat (windowEnv StandardNat w K) leastWindowD→w=L:=
    (negative_iff_leastWindow_total StandardNat StandardNat_PA _).mp hn
  rw [purePi1_positive_iff_unbounded_sigma_escape]
  constructor
  · intro hu f hs hf N
    obtain ⟨K,B,hk,hg,hc⟩:=hu f hs hf N
    obtain ⟨L,hl,_⟩:=ht K
    exact ⟨K,B,L,hk,hg,hl,(standard_escape_iff_lt_least K B L hl).mp hc⟩
  · intro ho f hs hf N
    obtain ⟨K,B,L,hk,hg,hl,hlt⟩:=ho f hs hf N
    exact ⟨K,B,hk,hg,(standard_escape_iff_lt_least K B L hl).mpr hlt⟩

#print axioms shifted_total
#print axioms standard_escape_iff_lt_least
#print axioms eventual_majorant_global
#print axioms noSigmaMajorant_iff_unbounded_escape
#print axioms purePi1_positive_iff_unbounded_sigma_escape
#print axioms purePi1_positive_iff_least_outruns
end ATG.PAResearch.L2629
