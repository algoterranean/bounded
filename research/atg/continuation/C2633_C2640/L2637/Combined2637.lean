import BadGraph2581
import DeltaClosure2621
import FiniteChoice2533
import FirstFailure2589
import LiteralBounded2621
import Mathlib.ModelTheory.Ultraproducts
import SigmaChecker2621

-- EXACT SOURCE: research/atg/continuation/C2585_C2592/L2589/FailureWindows2589.lean
namespace ATG.PAResearch.L2589
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

-- Free z,d,e. Guard zero degree, and collect all positive-degree failures.
def degreeGuardD : DFormula :=
  .imp (dle (.succ .zero) (.var 1))
    (substF (fun i=>if i=0 then .var 0 else if i=1 then .var 2 else .var 1) failureD)

theorem degreeGuard_eval (z d e:A.α) :
  feval A (push z (push d (fun _=>e))) degreeGuardD ↔
    (leP A (oneA A) d→NumericBad A P e d z) := by
  rw [←feval_expanded A C0]
  unfold degreeGuardD
  change (feval E _ (dle _ _)→feval E _ (substF _ failureD))↔_
  rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval]
  have he:Arithmetic.envT E (push z (push d (fun _=>e)))
      (fun i=>if i=0 then .var 0 else if i=1 then .var 2 else .var 1)=push z (pairEnv A e d) := by
    -- Failure formula only accesses slots 0,1,2, but pairEnv defaults to d.
    funext i; rcases i with _|_|_|i <;> rfl
  have hf:=(Iff.of_eq (congrArg (fun ρ:Arithmetic.Env E=>feval E ρ failureD) he)).trans (failure_eval A P z e d)
  exact imp_congr Iff.rfl hf

-- Free B,e,K; for every d<K with positive degree there is a failure z<B.
def rowWindowD : DFormula :=
  dallBelow (.var 2) (.imp (dle (.succ .zero) (.var 0)) (.ex
    (dand (dlt (.var 0) (.var 2))
      (substF (fun i=>if i=0 then .var 0 else if i=1 then .var 3 else .var 1) failureD))))

theorem rowWindow_eval (B e K:A.α):
    feval A (push B (push e (fun _=>K))) rowWindowD ↔
      ∀d,ltP A d K→leP A (oneA A) d→∃z,ltP A z B∧NumericBad A P e d z := by
  rw [←feval_expanded A C0]
  unfold rowWindowD
  rw [Arithmetic.dallBelow_eval E H]
  constructor
  · intro h d hd hpos
    have hm:=h d hd
    change feval E _ (dle _ _)→∃z,feval E _ (dand _ _) at hm
    rw [Arithmetic.dle_eval E H] at hm
    obtain ⟨z,hz⟩:=hm hpos
    rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.substF_eval] at hz
    have he:Arithmetic.envT E (push z (push d (push B (push e (fun _=>K)))))
        (fun i=>if i=0 then .var 0 else if i=1 then .var 3 else .var 1)=push z (pairEnv A e d):=by
      funext i;rcases i with _|_|i <;> rfl
    have hf:=(Iff.of_eq (congrArg (fun ρ:Arithmetic.Env E=>feval E ρ failureD) he)).trans (failure_eval A P z e d)
    exact ⟨z,hz.1,hf.mp hz.2⟩
  · intro h d hd
    change feval E _ (dle _ _)→∃z,feval E _ (dand _ _)
    rw [Arithmetic.dle_eval E H]
    intro hpos
    obtain ⟨z,hz,hbad⟩:=h d hd hpos
    refine ⟨z,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
    have he:Arithmetic.envT E (push z (push d (push B (push e (fun _=>K)))))
        (fun i=>if i=0 then .var 0 else if i=1 then .var 3 else .var 1)=push z (pairEnv A e d):=by
      funext i;rcases i with _|_|i <;> rfl
    have hf:=(Iff.of_eq (congrArg (fun ρ:Arithmetic.Env E=>feval E ρ failureD) he)).trans (failure_eval A P z e d)
    exact ⟨hz,hf.mpr hbad⟩

-- Actual PA collection produces a bound uniform over a possibly nonstandard rectangle.
theorem all_failures_window (hf:∀e d,leP A (oneA A) d→∃z,NumericBad A P e d z) (K:A.α):
    ∃B,∀e d,ltP A e K→ltP A d K→leP A (oneA A) d→
      ∃z,ltP A z B∧NumericBad A P e d z := by
  have hrow(e:A.α):∃B,feval A (push B (push e (fun _=>K))) rowWindowD := by
    have hd:∀d,ltP A d K→∃z,feval A (push z (push d (fun _=>e))) degreeGuardD := by
      intro d _
      by_cases hp:leP A (oneA A) d
      · obtain ⟨z,hz⟩:=hf e d hp
        exact ⟨z,(degreeGuard_eval A P _ _ _).mpr (fun _=>hz)⟩
      · exact ⟨A.zero,(degreeGuard_eval A P _ _ _).mpr (fun h=>False.elim (hp h))⟩
    obtain ⟨a,b,hab⟩:=actual_PA_collect A P degreeGuardD (fun _=>e) K hd
    refine ⟨A.succ a,(rowWindow_eval A P _ _ _).mpr ?_⟩
    intro d hdk hp
    refine ⟨beta E a b d,?_,(degreeGuard_eval A P _ _ _).mp (hab d hdk) hp⟩
    exact (lt_succ_le A C0 _ _).mpr (beta_residue_bounded A C0 _ _ _)
  obtain ⟨a,b,hab⟩:=actual_PA_collect A P rowWindowD (fun _=>K) K (fun e _=>hrow e)
  refine ⟨A.succ a,?_⟩
  intro e d hek hdk hp
  obtain ⟨z,hz,hbad⟩:=(rowWindow_eval A P _ _ _).mp (hab e hek) d hdk hp
  exact ⟨z,lt_trans A C0 _ _ _ hz ((lt_succ_le A C0 _ _).mpr (beta_residue_bounded A C0 _ _ _)),hbad⟩

theorem negative_iff_uniform_windows (ρ:A.Env):
    ¬feval A ρ PA_TDec ↔
      ∀K,∃B,∀e d,ltP A e K→ltP A d K→leP A (oneA A) d→
        ∃z,ltP A z B∧NumericBad A P e d z := by
  rw [numericD_exact A P,numericD_no_separate_valid A P]
  constructor
  · intro h
    exact all_failures_window A P (fun e d hd=>Classical.byContradiction
      (fun hn=>h ⟨e,d,hd,fun z hz=>hn ⟨z,hz⟩⟩))
  · rintro h ⟨e,d,hd,hsol⟩
    let K:=A.succ (A.add e d)
    obtain ⟨B,hB⟩:=h K
    have he:ltP A e K := (lt_succ_le A C0 _ _).mpr (add_ge_left A _ _)
    have hdd:ltP A d K := (lt_succ_le A C0 _ _).mpr (add_ge_right A C0 _ _)
    obtain ⟨z,_,hz⟩:=hB e d he hdd hd
    exact hsol z hz

#print axioms degreeGuard_eval
#print axioms rowWindow_eval
#print axioms all_failures_window
#print axioms negative_iff_uniform_windows
end ATG.PAResearch.L2589

-- EXACT SOURCE: research/atg/continuation/C2585_C2592/L2589/WindowGrowth2589.lean
namespace ATG.PAResearch.L2589
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def Covers (K B:A.α):Prop :=
  ∀e d,ltP A e K→ltP A d K→leP A (oneA A) d→∃z,ltP A z B∧NumericBad A P e d z

def windowEnv (B K:A.α):A.Env := push B (fun _=>K)
-- Free B,K. Collect every code row below K.
def windowD : DFormula :=
  dallBelow (.var 1) (substF (fun i=>if i=0 then .var 1 else if i=1 then .var 0 else .var 2) rowWindowD)

theorem window_eval (B K:A.α):
    feval E (windowEnv A B K) windowD ↔ Covers A P K B := by
  unfold windowD Covers
  rw [Arithmetic.dallBelow_eval E H]
  have he (e:A.α):Arithmetic.envT E (push e (windowEnv A B K))
      (fun i=>if i=0 then .var 1 else if i=1 then .var 0 else .var 2)=push B (push e (fun _=>K)):=by
    funext i;rcases i with _|_|i <;> rfl
  constructor
  · intro h e d heK hdK hpos
    have ht:=h e heK
    rw [Arithmetic.substF_eval,he,feval_expanded A C0,rowWindow_eval A P] at ht
    exact ht d hdK hpos
  · intro h e heK
    rw [Arithmetic.substF_eval,he,feval_expanded A C0,rowWindow_eval A P]
    exact fun d hd hp=>h e d heK hd hp

def windowPrefixD : DFormula :=
  dallBelow (.var 0) (.neg (substF (fun i=>if i=0 then .var 0 else .var 2) windowD))

theorem windowPrefix_eval (B K:A.α):
    feval E (windowEnv A B K) windowPrefixD↔∀x,ltP A x B→¬Covers A P K x := by
  unfold windowPrefixD
  rw [Arithmetic.dallBelow_eval E H]
  have he(x:A.α):Arithmetic.envT E (push x (windowEnv A B K))
      (fun i=>if i=0 then .var 0 else .var 2)=windowEnv A x K:=by
    funext i;cases i <;> rfl
  constructor
  · intro h x hx hc
    have h0:=h x hx
    change ¬feval E _ (substF _ windowD) at h0
    rw [Arithmetic.substF_eval,he,window_eval A P] at h0
    exact h0 hc
  · intro h x hx
    change ¬feval E _ (substF _ windowD)
    rw [Arithmetic.substF_eval,he,window_eval A P]
    exact h x hx

def leastWindowD : DFormula := dand windowD windowPrefixD

theorem leastWindow_eval (B K:A.α):
    feval A (windowEnv A B K) leastWindowD ↔
      Covers A P K B ∧∀x,ltP A x B→¬Covers A P K x := by
  rw [←feval_expanded A C0]
  unfold leastWindowD
  rw [Arithmetic.dand_eval,window_eval A P,windowPrefix_eval A P]

theorem leastWindow_total (K:A.α) (hf:∃B,Covers A P K B):
    ∃B,feval A (windowEnv A B K) leastWindowD∧
      ∀w,feval A (windowEnv A w K) leastWindowD→w=B := by
  classical
  have he:∃B,feval A (windowEnv A B K) leastWindowD := by
    by_contra hn
    have hb:feval E (windowEnv A A.zero K) windowPrefixD :=
      (windowPrefix_eval A P _ _).mpr (fun x hx=>False.elim (not_lt_zero A C0 _ hx))
    have hs (k:A.α) (hk:feval E (windowEnv A k K) windowPrefixD):
        feval E (windowEnv A (A.succ k) K) windowPrefixD := by
      apply (windowPrefix_eval A P _ _).mpr
      intro x hx
      rcases (lt_succ_cases A C0 _ _).mp hx with hlt|heq
      · exact (windowPrefix_eval A P _ _).mp hk x hlt
      · subst x
        intro hc
        exact hn ⟨k,(leastWindow_eval A P _ _).mpr ⟨hc,(windowPrefix_eval A P _ _).mp hk⟩⟩
    obtain ⟨B,hB⟩:=hf
    have hpre:=expanded_induction A C0 windowPrefixD (fun _=>K) hb hs (A.succ B)
    exact (windowPrefix_eval A P _ _).mp hpre B (lt_self_succ A C0 _) hB
  obtain ⟨B,hB⟩:=he
  refine ⟨B,hB,?_⟩
  intro w hw
  obtain ⟨hc,hp⟩:=(leastWindow_eval A P _ _).mp hB
  obtain ⟨hc',hp'⟩:=(leastWindow_eval A P _ _).mp hw
  exact ATG.PAResearch.L2525.le_antisymm A C0 _ _ (not_lt_le A C0 _ _ (fun h=>hp' B h hc))
    (not_lt_le A C0 _ _ (fun h=>hp w h hc'))

include P in
theorem negative_iff_leastWindow_total (ρ:A.Env):
    ¬feval A ρ PA_TDec ↔
      ∀K,∃B,feval A (windowEnv A B K) leastWindowD∧
        ∀w,feval A (windowEnv A w K) leastWindowD→w=B := by
  rw [negative_iff_uniform_windows A P]
  constructor
  · intro h K; exact leastWindow_total A P K (h K)
  · intro h K
    obtain ⟨B,hB,_⟩:=h K
    exact ⟨B,((leastWindow_eval A P _ _).mp hB).1⟩

-- The graph is literal pure-arithmetic syntax, total and unique in every PA model.
def ModelTotal (f:DFormula):Prop :=
  ∀ (M:Arithmetic.{0}),ModelsPA M→∀K,∃B,feval M (windowEnv M B K) f∧
    ∀w,feval M (windowEnv M w K) f→w=B

def PositivePA : Prop := ∃ M:Arithmetic.{0},ModelsPA M∧∃ρ:M.Env,feval M ρ PA_TDec

theorem no_positive_iff_model_total :
    ¬PositivePA ↔ ModelTotal leastWindowD := by
  constructor
  · intro h M PM K
    have hn:¬feval M (fun _=>M.zero) PA_TDec:=fun hp=>h ⟨M,PM,_,hp⟩
    exact (negative_iff_leastWindow_total M PM _).mp hn K
  · rintro h ⟨M,PM,ρ,hρ⟩
    exact (negative_iff_leastWindow_total M PM ρ).mpr (h M PM) hρ

-- Growth criterion in any fixed standard-carrier PA model, with no all-model
-- correctness premise on the candidate bound: only totality and standard coverage.
theorem positive_of_window_escape (S:Arithmetic.{0}) (PS:ModelsPA S)
    (escape:∀f:DFormula,ModelTotal f→∃K B,feval S (windowEnv S B K) f∧¬Covers S PS K B):
    PositivePA := by
  classical
  by_contra h
  have ht:ModelTotal leastWindowD:=(no_positive_iff_model_total).mp h
  obtain ⟨K,B,hg,hnot⟩:=escape leastWindowD ht
  exact hnot ((leastWindow_eval S PS _ _).mp hg).1

#print axioms window_eval
#print axioms windowPrefix_eval
#print axioms leastWindow_eval
#print axioms leastWindow_total
#print axioms negative_iff_leastWindow_total
#print axioms no_positive_iff_model_total
#print axioms positive_of_window_escape
end ATG.PAResearch.L2589

-- EXACT SOURCE: research/atg/continuation/C2585_C2592/L2589/StandardEscape2589.lean
namespace ATG.PAResearch.L2589
set_option maxHeartbeats 800000
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval push)

def StandardNat : Arithmetic.{0} where
  α:=Nat
  zero:=0
  succ:=Nat.succ
  add:=Nat.add
  mul:=Nat.mul
  le:=Nat.le
  lt:=Nat.lt
  rem:=Nat.mod

theorem StandardNat_PA : ModelsPA StandardNat := by
  constructor
  · intro p hp ρ
    simp [PeanoAxioms] at hp
    rcases hp with h|h|h|h|h|h
    · subst p; exact fun x=>Nat.succ_ne_zero x
    · subst p; exact fun x y h=>Nat.succ.inj h
    · subst p; exact fun x=>Nat.add_zero x
    · subst p; exact fun x y=>Nat.add_succ x y
    · subst p; exact fun x=>Nat.mul_zero x
    · subst p; exact fun x y=>Nat.mul_succ x y
  · intro f ρ hb hs n
    induction n with
    | zero=>exact hb
    | succ n ih=>exact hs n ih

theorem standard_term_eval (t:PATerm) (ρ:Nat→Nat):
    Arithmetic.teval StandardNat ρ t=t.evalE ρ := by
  induction t <;> simp_all [Arithmetic.teval,StandardNat,PATerm.evalE]

theorem standard_formula_eval (f:DFormula) (ρ:Nat→Nat):
    feval StandardNat ρ f ↔ f.evalE ρ := by
  have hp (x:Nat) (η:Nat→Nat):Arithmetic.push (A:=StandardNat) x η=pushE x η := by
    funext i;cases i <;> rfl
  induction f generalizing ρ with
  | eq s t=>
    change (Arithmetic.teval StandardNat ρ s=Arithmetic.teval StandardNat ρ t)↔_
    rw [standard_term_eval,standard_term_eval]
    rfl
  | neg f ih=>
    change (¬feval StandardNat ρ f)↔_
    exact not_congr (ih ρ)
  | imp f g ih jh=>
    change (feval StandardNat ρ f→feval StandardNat ρ g)↔_
    exact imp_congr (ih ρ) (jh ρ)
  | all f ih=>
    change (∀x:Nat,feval StandardNat (push x ρ) f)↔_
    exact forall_congr' (fun x=>by simpa only [hp] using ih (push (A:=StandardNat) x ρ))
  | ex f ih=>
    change (∃x:Nat,feval StandardNat (push x ρ) f)↔_
    exact exists_congr (fun x=>by simpa only [hp] using ih (push (A:=StandardNat) x ρ))

theorem standard_named_PeqNP (ρ:Nat→Nat):
    feval StandardNat ρ PA_TDec ↔ PNP.Complexity.PeqNP :=
  (standard_formula_eval _ _).trans (actual_PA_TDec_standard_iff ρ)

-- Escape criterion stated on ordinary numerical input/code bounds.
theorem standard_positive_of_escape
    (escape:∀f:DFormula,ModelTotal f→∃K B,feval StandardNat (windowEnv StandardNat B K) f∧
      ¬Covers StandardNat StandardNat_PA K B):
    PositivePA :=
  positive_of_window_escape StandardNat StandardNat_PA escape

-- Explicit standard negative model plus positive model under escape.  No
-- assertion of actual proof-system incompleteness absent the escape hypothesis.
theorem standard_pair_of_escape (hneg:¬feval StandardNat (fun _=>(0:Nat)) PA_TDec)
    (escape:∀f:DFormula,ModelTotal f→∃K B,feval StandardNat (windowEnv StandardNat B K) f∧
      ¬Covers StandardNat StandardNat_PA K B):
    (∃M:Arithmetic.{0},ModelsPA M∧∃ρ:M.Env,feval M ρ PA_TDec)∧
    (∃N:Arithmetic.{0},ModelsPA N∧∃ρ:N.Env,¬feval N ρ PA_TDec) :=
  ⟨standard_positive_of_escape escape,⟨StandardNat,StandardNat_PA,(fun _=>(0:Nat)),hneg⟩⟩

theorem standard_pair_of_PneNP_escape (hneg:¬PNP.Complexity.PeqNP)
    (escape:∀f:DFormula,ModelTotal f→∃K B,feval StandardNat (windowEnv StandardNat B K) f∧
      ¬Covers StandardNat StandardNat_PA K B):
    (∃M:Arithmetic.{0},ModelsPA M∧∃ρ:M.Env,feval M ρ PA_TDec)∧
    (∃N:Arithmetic.{0},ModelsPA N∧∃ρ:N.Env,¬feval N ρ PA_TDec) :=
  standard_pair_of_escape (fun h=>hneg ((standard_named_PeqNP (fun _=>(0:Nat))).mp h)) escape


theorem std_lt (x y:Nat):ltP StandardNat x y↔x<y := by
  change (∃d:Nat,x+Nat.succ d=y)↔_
  constructor
  · rintro ⟨d,rfl⟩;omega
  · intro h;exact ⟨y-x-1,by omega⟩

theorem std_positive (d:Nat):leP StandardNat (oneA StandardNat) d↔1≤d := by
  change (∃k:Nat,1+k=d)↔_
  constructor
  · rintro ⟨k,rfl⟩;omega
  · intro h;exact ⟨d-1,by omega⟩

-- A failed rectangle cover is exactly a genuine surviving historical
-- machine/degree candidate on all inputs below the proposed bound.
theorem standard_not_covers_iff (K B:Nat):
    ¬Covers StandardNat StandardNat_PA K B ↔
      ∃e d:Nat,e<K∧d<K∧1≤d∧∀z:Nat,z<B→¬NumericBad StandardNat StandardNat_PA e d z := by
  classical
  unfold Covers
  simp only [std_lt,std_positive]
  constructor
  · intro h
    by_contra hn
    apply h
    intro e d he hd hp
    by_contra hz
    exact hn ⟨e,d,he,hd,hp,fun z hzb hbad=>hz ⟨z,hzb,hbad⟩⟩
  · rintro ⟨e,d,he,hd,hp,h⟩ hall
    obtain ⟨z,hzb,hbad⟩:=hall e d he hd hp
    exact h z hzb hbad

-- Concrete finite window sufficient condition, not an assumption of a model.
def SurvivorEscape : Prop :=
  ∀f:DFormula,ModelTotal f→∃K B e d:Nat,
    feval StandardNat (windowEnv StandardNat B K) f∧e<K∧d<K∧1≤d∧
      ∀z:Nat,z<B→¬NumericBad StandardNat StandardNat_PA e d z

theorem positive_of_survivor_escape (h:SurvivorEscape):PositivePA := by
  apply standard_positive_of_escape
  intro f hf
  obtain ⟨K,B,e,d,hgraph,he,hd,hpos,hs⟩:=h f hf
  exact ⟨K,B,hgraph,(standard_not_covers_iff K B).mpr ⟨e,d,he,hd,hpos,hs⟩⟩

#print axioms StandardNat_PA
#print axioms standard_not_covers_iff
#print axioms positive_of_survivor_escape
#print axioms standard_named_PeqNP
#print axioms standard_pair_of_PneNP_escape
#print axioms standard_positive_of_escape
#print axioms standard_pair_of_escape
end ATG.PAResearch.L2589

-- EXACT SOURCE: research/atg/continuation/C2593_C2600/L2597/Totalization2597.lean
namespace ATG.PAResearch.L2597
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2589
open Arithmetic (feval push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0

-- Literal free B,K. Does there exist *any* covering bound for K?
def noWindowD : DFormula :=
  .neg (.ex (substF (fun i=>if i=0 then .var 0 else .var 2) windowD))

theorem noWindow_eval (B K:A.α):
    feval A (windowEnv A B K) noWindowD ↔ ¬∃x,Covers A P K x := by
  rw [←feval_expanded A C0]
  unfold noWindowD
  change (¬∃x,feval E (push x (windowEnv A B K)) (substF _ windowD))↔_
  have he (x:A.α):Arithmetic.envT E (push x (windowEnv A B K))
      (fun i=>if i=0 then .var 0 else .var 2)=windowEnv A x K:=by
    funext i;cases i <;> rfl
  have hx (x:A.α):feval E (push x (windowEnv A B K))
      (substF (fun i=>if i=0 then .var 0 else .var 2) windowD)↔Covers A P K x:=by
    rw [Arithmetic.substF_eval,he,window_eval A P]
  exact not_congr (exists_congr hx)

-- Critical distinction: arbitrary first-order definability permits this
-- totalization by a default, without any effective branch-selection procedure.
def totalWindowD : DFormula :=
  dor leastWindowD (dand (.eq (.var 0) .zero) noWindowD)

theorem totalWindow_eval (B K:A.α):
    feval A (windowEnv A B K) totalWindowD ↔
      (Covers A P K B∧∀x,ltP A x B→¬Covers A P K x)∨
      (B=A.zero∧¬∃x,Covers A P K x) := by
  unfold totalWindowD
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,leastWindow_eval A P,noWindow_eval A P]
  rfl

include P in
theorem totalWindow_total (K:A.α):
    ∃B,feval A (windowEnv A B K) totalWindowD ∧
      ∀w,feval A (windowEnv A w K) totalWindowD→w=B := by
  classical
  by_cases h:∃B,Covers A P K B
  · obtain ⟨B,hB,hu⟩:=leastWindow_total A P K h
    refine ⟨B,?_ ,?_⟩
    · exact (totalWindow_eval A P _ _).mpr (Or.inl ((leastWindow_eval A P _ _).mp hB))
    · intro w hw
      rcases (totalWindow_eval A P _ _).mp hw with h'|h'
      · exact hu w ((leastWindow_eval A P _ _).mpr h')
      · exact False.elim (h'.2 h)
  · refine ⟨A.zero,(totalWindow_eval A P _ _).mpr (Or.inr ⟨rfl,h⟩),?_⟩
    intro w hw
    rcases (totalWindow_eval A P _ _).mp hw with h'|h'
    · exact False.elim (h ⟨w,h'.1⟩)
    · exact h'.1

theorem totalWindow_modelTotal : ModelTotal totalWindowD :=
  fun M PM K=>totalWindow_total M PM K

theorem totalWindow_covers_of_negative (ρ:A.Env) (hneg:¬feval A ρ PA_TDec)
    (B K:A.α) (h:feval A (windowEnv A B K) totalWindowD):
    Covers A P K B := by
  obtain ⟨w,hw⟩:=(negative_iff_uniform_windows A P ρ).mp hneg K
  rcases (totalWindow_eval A P _ _).mp h with h'|h'
  · exact h'.1
  · exact False.elim (h'.2 ⟨w,hw⟩)

theorem no_standard_escape_of_PneNP (hne:¬PNP.Complexity.PeqNP):
    ¬SurvivorEscape := by
  intro hs
  obtain ⟨K,B,e,d,hg,he,hd,hpos,hsurvive⟩:=hs totalWindowD totalWindow_modelTotal
  have hn:¬feval StandardNat (fun _=>(0:Nat)) PA_TDec:=
    fun h=>hne ((standard_named_PeqNP (fun _=>(0:Nat))).mp h)
  have hc:=totalWindow_covers_of_negative StandardNat StandardNat_PA _ hn B K hg
  exact ((standard_not_covers_iff K B).mpr ⟨e,d,he,hd,hpos,hsurvive⟩) hc

-- The old sufficient premise is actually equivalent to standard P=NP.
theorem old_escape_iff_PeqNP : SurvivorEscape ↔ PNP.Complexity.PeqNP := by
  constructor
  · intro h
    exact Classical.byContradiction (fun hn=>no_standard_escape_of_PneNP hn h)
  · intro hp f hf
    have hd:= (standard_named_PeqNP (fun _=>(0:Nat))).mpr hp
    have hno:¬∀K,∃B,Covers StandardNat StandardNat_PA K B:=by
      intro h
      exact (negative_iff_uniform_windows StandardNat StandardNat_PA (fun _=>(0:Nat))).mpr h hd
    obtain ⟨K,hK⟩:=Classical.not_forall.mp hno
    obtain ⟨B,hB,_⟩:=hf StandardNat StandardNat_PA K
    have hnot:¬Covers StandardNat StandardNat_PA K B:=fun h=>hK ⟨B,h⟩
    obtain ⟨e,d,he,hdd,hpos,hs⟩:=(standard_not_covers_iff K B).mp hnot
    exact ⟨K,B,e,d,hB,he,hdd,hpos,hs⟩

#print axioms noWindow_eval
#print axioms totalWindow_eval
#print axioms totalWindow_total
#print axioms totalWindow_modelTotal
#print axioms totalWindow_covers_of_negative
#print axioms no_standard_escape_of_PneNP
#print axioms old_escape_iff_PeqNP
end ATG.PAResearch.L2597

-- EXACT SOURCE: research/atg/continuation/C2593_C2600/L2597/PaidGraph2597.lean
namespace ATG.PAResearch.L2597
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2589
open Arithmetic (feval teval push)

-- An effective finite-query syntax with the actual L2581 Bad as a single
-- atomic deterministic query. No arbitrary first-order truth atom and no
-- unbounded universal/existential constructor.
inductive Paid : DFormula→Type
  | eq (s t:PATerm):Paid (.eq s t)
  | lt (s t:PATerm):Paid (dlt s t)
  | le (s t:PATerm):Paid (dle s t)
  | bad : Paid failureD
  | neg {f}:Paid f→Paid (.neg f)
  | imp {f g}:Paid f→Paid g→Paid (.imp f g)
  | and {f g}:Paid f→Paid g→Paid (dand f g)
  | or {f g}:Paid f→Paid g→Paid (dor f g)
  | subst (s:TS) {f}:Paid f→Paid (substF s f)
  | all (t:PATerm) {f}:Paid f→Paid (dallBelow t f)
  | ex (t:PATerm) {f}:Paid f→Paid (dexBelow t f)

-- This is a Boolean executable evaluator relative solely to the native Bad
-- query. Bounded binders perform an actual finite list scan.
def evalPaid (bad:Nat→Nat→Nat→Bool) {f:DFormula} (p:Paid f) (ρ:Nat→Nat):Bool :=
  match p with
  | .eq s t=>decide (s.evalE ρ=t.evalE ρ)
  | .lt s t=>decide (s.evalE ρ<t.evalE ρ)
  | .le s t=>decide (s.evalE ρ≤t.evalE ρ)
  | .bad=>bad (ρ 1) (ρ 2) (ρ 0)
  | .neg p=>!(evalPaid bad p ρ)
  | .imp p q=>!(evalPaid bad p ρ)||evalPaid bad q ρ
  | .and p q=>evalPaid bad p ρ&&evalPaid bad q ρ
  | .or p q=>evalPaid bad p ρ||evalPaid bad q ρ
  | .subst s p=>evalPaid bad p (fun i=>(s i).evalE ρ)
  | .all t p=>(List.range (t.evalE ρ)).all (fun i=>evalPaid bad p (pushE i ρ))
  | .ex t p=>(List.range (t.evalE ρ)).any (fun i=>evalPaid bad p (pushE i ρ))

-- Exact historic leastWindowD is already in this paid class.
def paidRowWindow : Paid rowWindowD :=
  .all (.var 2) (.imp (.le (.succ .zero) (.var 0)) (.ex (.var 1)
    (.subst _ .bad)))

def paidWindow : Paid windowD := .all _ (.subst _ paidRowWindow)

def paidWindowPrefix : Paid windowPrefixD := .all _ (.neg (.subst _ paidWindow))

def paidLeastWindow : Paid leastWindowD := .and paidWindow paidWindowPrefix

-- Search targets are finite-test relations, whose unique satisfying output
-- is found by sequential unbounded search if total. Arbitrary first-order
-- definability is not allowed as a certificate that a graph is paid.
def PaidEscape : Prop :=
  ∀(f:DFormula),Nonempty (Paid f)→ModelTotal f→∃K B e d:Nat,
    feval StandardNat (windowEnv StandardNat B K) f∧e<K∧d<K∧1≤d∧
      ∀z:Nat,z<B→¬NumericBad StandardNat StandardNat_PA e d z

theorem positive_of_paid_escape (h:PaidEscape):PositivePA := by
  classical
  by_contra hn
  have ht:ModelTotal leastWindowD:=(no_positive_iff_model_total).mp hn
  obtain ⟨K,B,e,d,hg,he,hd,hpos,hs⟩:=h leastWindowD ⟨paidLeastWindow⟩ ht
  exact ((standard_not_covers_iff K B).mpr ⟨e,d,he,hd,hpos,hs⟩)
     ((leastWindow_eval StandardNat StandardNat_PA B K).mp hg).1

theorem pair_of_PneNP_paid_escape (hneg:¬PNP.Complexity.PeqNP) (h:PaidEscape):
    (∃M:Arithmetic.{0},ModelsPA M∧∃ρ:M.Env,feval M ρ PA_TDec)∧
    (∃N:Arithmetic.{0},ModelsPA N∧∃ρ:N.Env,¬feval N ρ PA_TDec) := by
  exact ⟨positive_of_paid_escape h,⟨StandardNat,StandardNat_PA,(fun _=>(0:Nat)),
    fun hp=>hneg ((standard_named_PeqNP (fun _=>(0:Nat))).mp hp)⟩⟩

#print axioms paidLeastWindow
#print axioms positive_of_paid_escape
#print axioms pair_of_PneNP_paid_escape
end ATG.PAResearch.L2597

-- EXACT SOURCE: research/atg/continuation/C2593_C2600/L2597/PaidEval2597.lean
namespace ATG.PAResearch.L2597
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 1200000
local notation "S" => StandardNat
local notation "PS" => StandardNat_PA
local notation "C0" => core_of_literal_PA S PS
local notation "E" => expanded S C0
local notation "H" => expanded_base S C0

theorem std_le (x y:Nat):leP S x y↔x≤y := by
  change (∃d:Nat,x+d=y)↔_
  constructor
  · rintro ⟨d,rfl⟩;omega
  · intro h;exact ⟨y-x,by omega⟩

theorem failure_any (ρ:Nat→Nat):
    feval S ρ failureD↔NumericBad S PS (ρ 1) (ρ 2) (ρ 0) := by
  rw [←feval_expanded S C0]
  unfold failureD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ failureMap=badEnv S (oneA S) (ρ 1) (ρ 2) (ρ 0):=by
    funext i;rcases i with _|_|_|i <;> rfl
  rw [he,badD_eval S PS]
  constructor
  · intro h;exact (boolRel_one S PS _ _ h).mp rfl
  · intro h;exact Or.inl ⟨h,rfl⟩

theorem paid_standard_eval (oracle:Nat→Nat→Nat→Bool)
    (spec:∀e d z,oracle e d z=true↔NumericBad S PS e d z)
    {f:DFormula} (p:Paid f) (ρ:Nat→Nat):
    evalPaid oracle p ρ=true↔feval S ρ f := by
  have hp (x:Nat) (η:Nat→Nat):push (A:=S) x η=pushE x η := by
    funext i;cases i <;> rfl
  induction p generalizing ρ with
  | eq s t =>
    change (decide (s.evalE ρ=t.evalE ρ)=true)↔teval S ρ s=teval S ρ t
    rw [standard_term_eval,standard_term_eval,decide_eq_true_eq]
  | lt s t =>
    change (decide (s.evalE ρ<t.evalE ρ)=true)↔_
    rw [decide_eq_true_eq,dlt_eval_pure S,std_lt,standard_term_eval,standard_term_eval]
  | le s t =>
    change (decide (s.evalE ρ≤t.evalE ρ)=true)↔_
    rw [decide_eq_true_eq,dle_eval_pure S,std_le,standard_term_eval,standard_term_eval]
  | bad =>
    change (oracle (ρ 1) (ρ 2) (ρ 0)=true)↔_
    rw [spec,failure_any]
  | neg p ih =>
    change ((! (evalPaid oracle p ρ))=true)↔_
    have hb:((!(evalPaid oracle p ρ))=true)↔¬(evalPaid oracle p ρ=true):=by
      cases evalPaid oracle p ρ <;> simp
    exact hb.trans (not_congr (ih ρ))
  | imp p q ih jh =>
    change ((! (evalPaid oracle p ρ)||evalPaid oracle q ρ)=true)↔_
    rw [Bool.or_eq_true]
    have hb:((!(evalPaid oracle p ρ))=true)↔¬(evalPaid oracle p ρ=true):=by
      cases evalPaid oracle p ρ <;> simp
    exact (or_congr (hb.trans (not_congr (ih ρ))) (jh ρ)).trans (by
      classical
      change (¬feval S ρ _∨feval S ρ _)↔(feval S ρ _→feval S ρ _)
      tauto)
  | and p q ih jh =>
    change ((evalPaid oracle p ρ&&evalPaid oracle q ρ)=true)↔_
    rw [Bool.and_eq_true,Arithmetic.dand_eval]
    exact and_congr (ih ρ) (jh ρ)
  | or p q ih jh =>
    change ((evalPaid oracle p ρ||evalPaid oracle q ρ)=true)↔_
    rw [Bool.or_eq_true,Arithmetic.dor_eval]
    exact or_congr (ih ρ) (jh ρ)
  | subst s p ih =>
    change (evalPaid oracle p (fun i=>(s i).evalE ρ)=true)↔_
    rw [Arithmetic.substF_eval]
    have he : Arithmetic.envT S ρ s=(fun i=>(s i).evalE ρ):=by
      funext i; exact standard_term_eval (s i) ρ
    rw [he]
    exact ih _
  | all t p ih =>
    change (List.all (List.range (t.evalE ρ)) (fun i=>evalPaid oracle p (pushE i ρ))=true)↔_
    rw [←feval_expanded S C0,Arithmetic.dallBelow_eval E H,List.all_eq_true]
    have ht:teval E ρ t=t.evalE ρ:=(teval_expanded S C0 ρ t).trans (standard_term_eval t ρ)
    rw [ht]
    constructor
    · intro hall x hx
      have hx':(show Nat from x)<t.evalE ρ:=(std_lt _ _).mp hx
      have h:=hall x (List.mem_range.mpr hx')
      apply (feval_expanded S C0 _ _).mpr
      exact (ih _).mp h
    · intro hall x hx
      have hx':ltP S x (t.evalE ρ):=(std_lt _ _).mpr (List.mem_range.mp hx)
      have h:feval E (push x ρ) _:=hall x hx'
      apply (ih _).mpr
      exact (feval_expanded S C0 _ _).mp h
  | ex t p ih =>
    change (List.any (List.range (t.evalE ρ)) (fun i=>evalPaid oracle p (pushE i ρ))=true)↔_
    rw [←feval_expanded S C0,Arithmetic.dexBelow_eval E H,List.any_eq_true]
    have ht:teval E ρ t=t.evalE ρ:=(teval_expanded S C0 ρ t).trans (standard_term_eval t ρ)
    rw [ht]
    constructor
    · rintro ⟨x,hx,h⟩
      refine ⟨x,(std_lt _ _).mpr (List.mem_range.mp hx),?_⟩
      apply (feval_expanded S C0 _ _).mpr
      exact (ih _).mp h
    · rintro ⟨x,hx,h⟩
      refine ⟨x,List.mem_range.mpr ((std_lt _ _).mp hx),?_⟩
      apply (ih _).mpr
      exact (feval_expanded S C0 _ _).mp h

#print axioms std_le
#print axioms failure_any
#print axioms paid_standard_eval
end ATG.PAResearch.L2597

-- EXACT SOURCE: research/atg/continuation/C2593_C2600/L2597/GuardedTruth2597.lean
namespace ATG.PAResearch.L2597
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2589
open Arithmetic (feval push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

-- General paid finite guard, with sole free input x and all other slots zero.
def Violates (f:DFormula) (x:A.α):Prop :=
  feval A (push x (fun _=>A.zero)) f
def NoViolation (f:DFormula):Prop := ∀x,¬Violates A f x
def guardD (f:DFormula):DFormula :=
  dexBelow (.var 0) (substF (fun i=>if i=0 then .var 0 else .zero) f)
def guardedWindowD (f:DFormula):DFormula := dor windowD (guardD f)
def prefD (g:DFormula):DFormula :=
  dallBelow (.var 0) (.neg (substF (fun i=>if i=0 then .var 0 else .var 2) g))
def minD (g:DFormula):DFormula := dand g (prefD g)

def paidGuard {f} (p:Paid f):Paid (guardD f):=.ex _ (.subst _ p)
def paidGuarded {f} (p:Paid f):Paid (guardedWindowD f):=.or paidWindow (paidGuard p)
def paidMin {g} (p:Paid g):Paid (minD g):=.and p (.all _ (.neg (.subst _ p)))

include P in
theorem guard_eval (f:DFormula) (B K:A.α):
    feval A (windowEnv A B K) (guardD f)↔∃x,ltP A x B∧Violates A f x := by
  rw [←feval_expanded A C0]
  unfold guardD
  rw [Arithmetic.dexBelow_eval E H]
  have hs (x:A.α):Arithmetic.envT E (push x (windowEnv A B K))
      (fun i=>if i=0 then .var 0 else .zero)=push x (fun _=>A.zero):=by
    funext i;cases i <;> rfl
  have hx (x:A.α):feval E (push x (windowEnv A B K))
      (substF (fun i=>if i=0 then .var 0 else .zero) f)↔Violates A f x:=by
    rw [Arithmetic.substF_eval,hs,feval_expanded A C0]
    rfl
  constructor
  · rintro ⟨x,hlt,hf⟩;exact ⟨x,hlt,(hx x).mp hf⟩
  · rintro ⟨x,hlt,hf⟩;exact ⟨x,hlt,(hx x).mpr hf⟩

theorem guarded_eval (f:DFormula) (B K:A.α):
    feval A (windowEnv A B K) (guardedWindowD f)↔
      Covers A P K B∨∃x,ltP A x B∧Violates A f x := by
  unfold guardedWindowD
  rw [Arithmetic.dor_eval,guard_eval A P,←feval_expanded A C0 (windowEnv A B K) windowD,window_eval A P]

theorem pref_eval (g:DFormula) (B K:A.α):
    feval E (windowEnv A B K) (prefD g)↔
      ∀x,ltP A x B→¬feval E (windowEnv A x K) g := by
  unfold prefD
  rw [Arithmetic.dallBelow_eval E H]
  have he(x:A.α):Arithmetic.envT E (push x (windowEnv A B K))
      (fun i=>if i=0 then .var 0 else .var 2)=windowEnv A x K:=by
    funext i;cases i <;> rfl
  constructor
  · intro h x hx hc
    have h0:=h x hx
    change ¬feval E _ (substF _ g) at h0
    rw [Arithmetic.substF_eval,he] at h0
    exact h0 hc
  · intro h x hx
    change ¬feval E _ (substF _ g)
    rw [Arithmetic.substF_eval,he]
    exact h x hx

theorem min_eval (g:DFormula) (B K:A.α):
    feval A (windowEnv A B K) (minD g)↔
      feval E (windowEnv A B K) g∧∀x,ltP A x B→¬feval E (windowEnv A x K) g := by
  rw [←feval_expanded A C0]
  unfold minD
  rw [Arithmetic.dand_eval,pref_eval A P]

include P in
theorem min_total (g:DFormula) (K:A.α) (hf:∃B,feval A (windowEnv A B K) g):
    ∃B,feval A (windowEnv A B K) (minD g)∧∀w,feval A (windowEnv A w K) (minD g)→w=B := by
  classical
  have he:∃B,feval A (windowEnv A B K) (minD g) := by
    by_contra hn
    have hb:feval E (windowEnv A A.zero K) (prefD g) :=
      (pref_eval A P _ _ _).mpr (fun x hx=>False.elim (not_lt_zero A C0 _ hx))
    have hs (k:A.α) (hk:feval E (windowEnv A k K) (prefD g)):
        feval E (windowEnv A (A.succ k) K) (prefD g) := by
      apply (pref_eval A P _ _ _).mpr
      intro x hx
      rcases (lt_succ_cases A C0 _ _).mp hx with hlt|heq
      · exact (pref_eval A P _ _ _).mp hk x hlt
      · subst x
        intro hc
        exact hn ⟨k,(min_eval A P _ _ _).mpr ⟨hc,(pref_eval A P _ _ _).mp hk⟩⟩
    obtain ⟨B,hB⟩:=hf
    have hpre:=expanded_induction A C0 (prefD g) (fun _=>K) hb hs (A.succ B)
    exact (pref_eval A P _ _ _).mp hpre B (lt_self_succ A C0 _)
      ((feval_expanded A C0 _ _).mpr hB)
  obtain ⟨B,hB⟩:=he
  refine ⟨B,hB,?_⟩
  intro w hw
  obtain ⟨hc,hp⟩:=(min_eval A P _ _ _).mp hB
  obtain ⟨hc',hp'⟩:=(min_eval A P _ _ _).mp hw
  exact ATG.PAResearch.L2525.le_antisymm A C0 _ _ (not_lt_le A C0 _ _ (fun h=>hp' B h hc))
    (not_lt_le A C0 _ _ (fun h=>hp w h hc'))

def GuardPositive (f:DFormula):Prop :=
  ∃M:Arithmetic.{0},ModelsPA M∧NoViolation M f∧∃ρ:M.Env,feval M ρ PA_TDec

-- A true universal assertion over an actual paid predicate does not overcome
-- the repaired escape premise. Otherwise bare PA can totalize finite search
-- by dovetailing bounded guard violations with candidate failure coverage.
theorem paid_escape_guard_positive {f:DFormula} (p:Paid f)
    (hstd:NoViolation StandardNat f) (h:PaidEscape):
    GuardPositive f := by
  classical
  by_contra hn
  have ht:ModelTotal (minD (guardedWindowD f)) := by
    intro M PM K
    apply min_total M PM
    by_cases hviol:∃x,Violates M f x
    · obtain ⟨x,hx⟩:=hviol
      exact ⟨M.succ x,(guarded_eval M PM _ _ _).mpr (Or.inr
        ⟨x,lt_self_succ M (core_of_literal_PA M PM) _,hx⟩)⟩
    · have hnot:¬feval M (fun _=>M.zero) PA_TDec:=fun hp=>
        hn ⟨M,PM,fun x hx=>hviol ⟨x,hx⟩,_,hp⟩
      obtain ⟨B,hB⟩:=(negative_iff_uniform_windows M PM _).mp hnot K
      exact ⟨B,(guarded_eval M PM _ _ _).mpr (Or.inl hB)⟩
  obtain ⟨K,B,e,d,hg,he,hd,hpos,hs⟩:=h _ ⟨paidMin (paidGuarded p)⟩ ht
  have hm:=((min_eval StandardNat StandardNat_PA _ _ _).mp hg).1
  have hv:feval StandardNat (windowEnv StandardNat B K) (guardedWindowD f):=
    (feval_expanded StandardNat (core_of_literal_PA StandardNat StandardNat_PA) _ _).mp hm
  have hc:Covers StandardNat StandardNat_PA K B:=by
    rcases (guarded_eval StandardNat StandardNat_PA _ _ _).mp hv with hcov|⟨x,_,hx⟩
    · exact hcov
    · exact False.elim (hstd x hx)
  exact ((standard_not_covers_iff K B).mpr ⟨e,d,he,hd,hpos,hs⟩) hc

#print axioms paidMin
#print axioms guard_eval
#print axioms guarded_eval
#print axioms min_eval
#print axioms min_total
#print axioms paid_escape_guard_positive
end ATG.PAResearch.L2597

-- EXACT SOURCE: research/atg/continuation/C2609_C2616/L2613/ArithmeticUltra2613.lean
namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2597
open Arithmetic (feval teval push)
open Filter
open scoped Filter
set_option maxHeartbeats 1500000

variable {ι:Type} (U:Ultrafilter ι) (A:ι→Arithmetic.{0})
local notation "F" => (U : Filter ι)
def Fam (A:ι→Arithmetic.{0}) (i:ι):Type := (A i).α
abbrev Carrier := (F).Product (Fam A)
def mk (x:∀i,(A i).α):Carrier U A := Quotient.mk'' x

theorem mk_eq (x y:∀i,(A i).α):
    mk U A x=mk U A y↔∀ᶠ i in U,x i=y i  := by
  unfold mk
  exact Quotient.eq''

noncomputable def ultraArithmetic : Arithmetic.{0} where
  α:=Carrier U A
  zero:=mk U A (fun i=>(A i).zero)
  succ:=Quotient.map' (fun x i=>(A i).succ (x i))
    (fun _ _ h=>Filter.Eventually.mono h (fun i hi=>congrArg (A i).succ hi))
  add:=Quotient.map₂ (fun x y i=>(A i).add (x i) (y i))
    (fun _ _ hx _ _ hy=>Filter.Eventually.mono (hx.and hy) (fun i hi=>congrArg₂ (A i).add hi.1 hi.2))
  mul:=Quotient.map₂ (fun x y i=>(A i).mul (x i) (y i))
    (fun _ _ hx _ _ hy=>Filter.Eventually.mono (hx.and hy) (fun i hi=>congrArg₂ (A i).mul hi.1 hi.2))
  le:=fun _ _=>False
  lt:=fun _ _=>False
  rem:=fun _ _=>mk U A (fun i=>(A i).zero)

local notation "M" => ultraArithmetic U A

def mkEnv (ρ:Nat→∀i,(A i).α):Arithmetic.Env M := fun j=>mk U A (ρ j)
def coordEnv (ρ:Nat→∀i,(A i).α) (i:ι):Arithmetic.Env (A i) := fun j=>ρ j i
def pushProd (x:∀i,(A i).α) (ρ:Nat→∀i,(A i).α):Nat→∀i,(A i).α
  | 0=>x
  | n+1=>ρ n

theorem push_mk (x:∀i,(A i).α) (ρ:Nat→∀i,(A i).α):
    push (A:=M) (mk U A x) (mkEnv U A ρ)=mkEnv U A (pushProd A x ρ):=by
  funext j;cases j <;> rfl

theorem push_coord (x:∀i,(A i).α) (ρ:Nat→∀i,(A i).α) (i:ι):
    push (A:=A i) (x i) (coordEnv A ρ i)=coordEnv A (pushProd A x ρ) i := by
  funext j;cases j <;> rfl

theorem term_los (ρ:Nat→∀i,(A i).α) (t:PATerm):
    teval M (mkEnv U A ρ) t=mk U A (fun i=>teval (A i) (coordEnv A ρ i) t) := by
  induction t with
  | zero=>rfl
  | var j=>rfl
  | succ t ih=>change (M).succ (teval M _ t)=_;rw [ih];rfl
  | add t s ih jh=>change (M).add (teval M _ t) (teval M _ s)=_;rw [ih,jh];rfl
  | mul t s ih jh=>change (M).mul (teval M _ t) (teval M _ s)=_;rw [ih,jh];rfl

-- Actual literal DFormula semantic Łoś lemma, preserving all arbitrary
-- numeral parameters, not only sentences or standard carrier truth.
theorem formula_los (ρ:Nat→∀i,(A i).α) (f:DFormula):
    feval M (mkEnv U A ρ) f↔∀ᶠ i in U,feval (A i) (coordEnv A ρ i) f:=by
  induction f generalizing ρ with
  | eq t s=>
    change (teval M (mkEnv U A ρ) t=teval M (mkEnv U A ρ) s)↔(∀ᶠ i in U,teval (A i) (coordEnv A ρ i) t=teval (A i) (coordEnv A ρ i) s)
    rw [term_los U A,term_los U A,mk_eq U A]
  | neg f ih=>
    change (¬feval M (mkEnv U A ρ) f)↔∀ᶠ i in U,¬feval (A i) (coordEnv A ρ i) f
    rw [ih,Ultrafilter.eventually_not]
  | imp f g ih jh=>
    change (feval M (mkEnv U A ρ) f→feval M (mkEnv U A ρ) g)↔∀ᶠ i in U,feval (A i) (coordEnv A ρ i) f→feval (A i) (coordEnv A ρ i) g
    rw [ih,jh,Ultrafilter.eventually_imp]
  | all f ih=>
    change (∀x:Carrier U A,feval M (push x (mkEnv U A ρ)) f)↔
      ∀ᶠ i in U,∀x:(A i).α,feval (A i) (push x (coordEnv A ρ i)) f
    have h (x:∀i,(A i).α):feval M (push (mk U A x) (mkEnv U A ρ)) f↔
        ∀ᶠ i in U,feval (A i) (push (x i) (coordEnv A ρ i)) f := by
      rw [push_mk,ih]
      simp only [push_coord]
    constructor
    · intro hall
      classical
      by_contra hn
      have hbad:∀ᶠ i in U,¬∀x:(A i).α,feval (A i) (push x (coordEnv A ρ i)) f :=
        Ultrafilter.eventually_not.mpr hn
      let x:∀i,(A i).α:=fun i=>if hi:∃y,¬feval (A i) (push y (coordEnv A ρ i)) f then Classical.choose hi else (A i).zero
      have hn':∀ᶠ i in U,¬feval (A i) (push (x i) (coordEnv A ρ i)) f:=hbad.mono (fun i hi=>by
        have he:=Classical.not_forall.mp hi
        dsimp [x];rw [dif_pos he];exact Classical.choose_spec he)
      exact (Ultrafilter.eventually_not.mp hn') ((h x).mp (hall (mk U A x)))
    · intro hall x
      obtain ⟨y,rfl⟩:=Quotient.exists_rep x
      exact (h y).mpr (hall.mono fun i hi=>hi (y i))
  | ex f ih=>
    change (∃x:Carrier U A,feval M (push x (mkEnv U A ρ)) f)↔
      ∀ᶠ i in U,∃x:(A i).α,feval (A i) (push x (coordEnv A ρ i)) f
    have h (x:∀i,(A i).α):feval M (push (mk U A x) (mkEnv U A ρ)) f↔
        ∀ᶠ i in U,feval (A i) (push (x i) (coordEnv A ρ i)) f := by
      rw [push_mk,ih]
      simp only [push_coord]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩:=Quotient.exists_rep x
      exact ((h y).mp hx).mono (fun i hi=>⟨y i,hi⟩)
    · intro hex
      classical
      let x:∀i,(A i).α:=fun i=>if hi:∃y,feval (A i) (push y (coordEnv A ρ i)) f then Classical.choose hi else (A i).zero
      exact ⟨mk U A x,(h x).mpr (hex.mono fun i hi=>by dsimp [x];rw [dif_pos hi];exact Classical.choose_spec hi)⟩

#print axioms mk_eq
#print axioms term_los
#print axioms formula_los
end ATG.PAResearch.L2613

-- EXACT SOURCE: research/atg/continuation/C2609_C2616/L2613/PAUltra2613.lean
namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval push)
open Filter
open scoped Filter
set_option maxHeartbeats 1800000
variable {ι:Type} (U:Ultrafilter ι) (A:ι→Arithmetic.{0})
local notation "M" => ultraArithmetic U A

theorem lift_env (ρ:Arithmetic.Env M):
    ∃r:Nat→∀i,(A i).α,ρ=mkEnv U A r := by
  classical
  have h (j:Nat):∃x:∀i,(A i).α,mk U A x=ρ j := Quotient.exists_rep (ρ j)
  refine ⟨fun j=>Classical.choose (h j),?_⟩
  funext j
  exact (Classical.choose_spec (h j)).symm

theorem step_los (f:DFormula) (r:Nat→∀i,(A i).α)
    (hs:∀x:(M).α,feval M (push x (mkEnv U A r)) f→feval M (push ((M).succ x) (mkEnv U A r)) f):
    ∀ᶠ i in U,∀x:(A i).α,feval (A i) (push x (coordEnv A r i)) f→
      feval (A i) (push ((A i).succ x) (coordEnv A r i)) f := by
  classical
  by_contra hn
  have hbad:∀ᶠ i in U,¬∀x:(A i).α,feval (A i) (push x (coordEnv A r i)) f→
      feval (A i) (push ((A i).succ x) (coordEnv A r i)) f := Ultrafilter.eventually_not.mpr hn
  let Good (i:ι) (x:(A i).α):Prop:=feval (A i) (push x (coordEnv A r i)) f
  let Bad (i:ι) (x:(A i).α):Prop:=Good i x∧¬Good i ((A i).succ x)
  let x:∀i,(A i).α:=fun i=>if hi:∃y,Bad i y then Classical.choose hi else (A i).zero
  have hx:∀ᶠ i in U,Bad i (x i) := hbad.mono (fun i hi=>by
    have he:∃y,Bad i y:=by
      obtain ⟨y,hy⟩:=Classical.not_forall.mp hi
      exact ⟨y,Classical.not_imp.mp hy⟩
    dsimp [x];rw [dif_pos he];exact Classical.choose_spec he)
  have transfer (y:∀i,(A i).α):feval M (push (mk U A y) (mkEnv U A r)) f↔
      ∀ᶠ i in U,Good i (y i) := by
    unfold Good
    rw [push_mk,formula_los]
    simp only [push_coord]
  have hprev:feval M (push (mk U A x) (mkEnv U A r)) f :=
    (transfer x).mpr (hx.mono (fun i h=>h.1))
  have hnxt:=hs (mk U A x) hprev
  have htrue:∀ᶠ i in U,Good i ((A i).succ (x i)):=(transfer (fun i=>(A i).succ (x i))).mp hnxt
  have hfalse:∀ᶠ i in U,¬Good i ((A i).succ (x i)):=hx.mono (fun i h=>h.2)
  exact (Ultrafilter.eventually_not.mp hfalse) htrue

theorem ultra_PA (hPA:∀i,ModelsPA (A i)):ModelsPA M := by
  constructor
  · intro f hf ρ
    obtain ⟨r,rfl⟩:=lift_env U A ρ
    apply (formula_los U A _ _).mpr
    exact Filter.Eventually.of_forall (fun i=>(hPA i).1 f hf _)
  · intro f ρ hb hs x
    obtain ⟨r,rfl⟩:=lift_env U A ρ
    have hbase:∀ᶠ i in U,feval (A i) (push (A i).zero (coordEnv A r i)) f := by
      have hb':feval M (mkEnv U A (pushProd A (fun i=>(A i).zero) r)) f:=by
        rw [←push_mk];exact hb
      have h:=(formula_los U A _ _).mp hb'
      simpa only [←push_coord] using h
    have hstep:=step_los U A f r hs
    obtain ⟨y,rfl⟩:=Quotient.exists_rep x
    change feval M (push (mk U A y) (mkEnv U A r)) f
    rw [push_mk]
    apply (formula_los U A _ _).mpr
    exact (hbase.and hstep).mono (fun i hi=>by
      rw [←push_coord]
      exact (hPA i).2 f (coordEnv A r i) hi.1 hi.2 (y i))

#print axioms lift_env
#print axioms step_los
#print axioms ultra_PA
end ATG.PAResearch.L2613

-- EXACT SOURCE: research/atg/continuation/C2609_C2616/L2613/AllGuards2613.lean
namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597
open Arithmetic (feval push)
open Filter
open scoped Filter
set_option maxHeartbeats 1600000

-- Exactly the true universal finite-test assertions of L2597.
def TrueGuard := {f:DFormula // Nonempty (Paid f) ∧ NoViolation StandardNat f}

def joined : List TrueGuard→DFormula
  | []=>.neg (.eq .zero .zero)
  | g::gs=>dor g.val (joined gs)

noncomputable def joinedPaid (l:List TrueGuard):Paid (joined l) :=
  match l with
  | []=>.neg (.eq .zero .zero)
  | g::gs=>.or (Classical.choice g.property.1) (joinedPaid gs)

theorem joinedTrue (l:List TrueGuard):NoViolation StandardNat (joined l) := by
  induction l with
  | nil=>intro x h;exact h rfl
  | cons g gs ih=>
    intro x h
    unfold Violates joined at h
    rcases (Arithmetic.dor_eval _ _ _ _).mp h with hg|hgs
    · exact g.property.2 x hg
    · exact ih x hgs

theorem joinedMember (M:Arithmetic) (l:List TrueGuard)
    (h:NoViolation M (joined l)) (g:TrueGuard) (hg:g∈l):NoViolation M g.val := by
  induction l with
  | nil=>simp at hg
  | cons a l ih=>
    rcases List.mem_cons.mp hg with rfl|hg
    · intro x hx
      exact h x ((Arithmetic.dor_eval _ _ _ _).mpr (Or.inl hx))
    · apply ih _ hg
      intro x hx
      exact h x ((Arithmetic.dor_eval _ _ _ _).mpr (Or.inr hx))

theorem finite_positive (h:PaidEscape) (s:Finset TrueGuard):
    ∃M:Arithmetic.{0},ModelsPA M∧(∀g∈s,NoViolation M g.val)∧∃ρ:M.Env,feval M ρ PA_TDec := by
  classical
  obtain ⟨M,PM,hg,ρ,hp⟩:=paid_escape_guard_positive (joinedPaid s.toList) (joinedTrue s.toList) h
  exact ⟨M,PM,fun g hg'=>joinedMember M s.toList hg g (Finset.mem_toList.mpr hg'),ρ,hp⟩

noncomputable def component (h:PaidEscape) (s:Finset TrueGuard):Arithmetic.{0}:=
  Classical.choose (finite_positive h s)
theorem component_PA (h:PaidEscape) (s:Finset TrueGuard):ModelsPA (component h s):=
  (Classical.choose_spec (finite_positive h s)).1
theorem component_guard (h:PaidEscape) (s:Finset TrueGuard) (g:TrueGuard) (hg:g∈s):
    NoViolation (component h s) g.val :=
  (Classical.choose_spec (finite_positive h s)).2.1 g hg
noncomputable def component_env (h:PaidEscape) (s:Finset TrueGuard):Arithmetic.Env (component h s):=
  Classical.choose (Classical.choose_spec (finite_positive h s)).2.2
theorem component_positive (h:PaidEscape) (s:Finset TrueGuard):
    feval (component h s) (component_env h s) PA_TDec:=
  Classical.choose_spec (Classical.choose_spec (finite_positive h s)).2.2

noncomputable def tailUltra : Ultrafilter (Finset TrueGuard):=
  Ultrafilter.of (Filter.atTop : Filter (Finset TrueGuard))

theorem guard_eventually (g:TrueGuard):∀ᶠ s in (tailUltra : Filter (Finset TrueGuard)),g∈s:=by
  classical
  unfold tailUltra
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  exact Filter.eventually_atTop.2 ⟨{g},fun s hs=>hs (Finset.mem_singleton_self g)⟩

-- Single genuine PA model for D and all true paid-universal assertions
-- simultaneously, using the actual DFormula ultraproduct, not an
-- assumption of their joint consistency.
theorem all_guards_positive (h:PaidEscape):
    ∃M:Arithmetic.{0},ModelsPA M∧(∀g:TrueGuard,NoViolation M g.val)∧∃ρ:M.Env,feval M ρ PA_TDec := by
  classical
  let U:=tailUltra
  let A:=component h
  let M:=ultraArithmetic U A
  refine ⟨M,ultra_PA U A (component_PA h),?_,?_⟩
  · intro g x hx
    obtain ⟨r,rfl⟩:=Quotient.exists_rep x
    have hlarge:∀ᶠ s in (U : Filter (Finset TrueGuard)),g∈s:=guard_eventually g
    have hneg:∀ᶠ s in (U : Filter (Finset TrueGuard)),¬feval (A s) (push (r s) (fun _=>(A s).zero)) g.val :=
      hlarge.mono (fun s hs=>component_guard h s g hs (r s))
    let env:Nat→∀s,(A s).α := pushProd A r (fun _ s=>(A s).zero)
    have hneg':∀ᶠ s in (U : Filter (Finset TrueGuard)),feval (A s) (coordEnv A env s) (.neg g.val):=by
      simpa only [env,←push_coord,Arithmetic.feval] using hneg
    have hmodel:feval M (mkEnv U A env) (.neg g.val):=(formula_los U A _ _).mpr hneg'
    change ¬feval M (mkEnv U A env) g.val at hmodel
    rw [show env=pushProd A r (fun _ s=>(A s).zero) from rfl,←push_mk] at hmodel
    exact hmodel hx
  · let r:Nat→∀s,(A s).α := fun j s=>component_env h s j
    refine ⟨mkEnv U A r,(formula_los U A _ _).mpr ?_⟩
    exact Filter.Eventually.of_forall (fun s=>component_positive h s)

#print axioms joinedTrue
#print axioms joinedMember
#print axioms finite_positive
#print axioms guard_eventually
#print axioms all_guards_positive
end ATG.PAResearch.L2613

-- EXACT SOURCE: research/atg/continuation/C2609_C2616/L2613/Pi1Guard2613.lean
namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597
open Arithmetic (feval push)
set_option maxHeartbeats 1700000
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def assign (ρ:A.Env):List A.α→A.Env
  | []=>ρ
  | x::xs=>assign (push x ρ) xs

theorem assign_tail (ρ:A.Env) (l:List A.α) (j:Nat):
    assign A ρ l (l.length+j)=ρ j := by
  induction l generalizing ρ j with
  | nil=>simp [assign]
  | cons x l ih=>
    change assign A (push x ρ) l (l.length+1+j)=ρ j
    rw [show l.length+1+j=l.length+(j+1) by omega,ih]
    rfl

theorem assign_inner (ρ η:A.Env) (l:List A.α) (i:Nat) (hi:i<l.length):
    assign A ρ l i=assign A η l i := by
  induction l generalizing ρ η i with
  | nil=>simp at hi
  | cons x l ih=>
    by_cases h:i<l.length
    · exact ih _ _ _ h
    · have he:i=l.length:=by simp at hi;omega
      subst i
      change assign A (push x ρ) l l.length=assign A (push x η) l l.length
      have h1:=assign_tail A (push x ρ) l 0
      have h2:=assign_tail A (push x η) l 0
      exact h1.trans h2.symm

def allK : Nat→DFormula→DFormula
  | 0,f=>f
  | k+1,f=>.all (allK k f)

theorem allK_eval (k:Nat) (f:DFormula) (ρ:A.Env):
    feval A ρ (allK k f)↔∀l:List A.α,l.length=k→feval A (assign A ρ l) f:=by
  induction k generalizing ρ with
  | zero=>
    constructor
    · intro h l hl
      have h0:l=[]:=List.length_eq_zero_iff.mp hl
      subst l;exact h
    · intro h;exact h [] rfl
  | succ k ih=>
    change (∀x:A.α,feval A (push x ρ) (allK k f))↔_
    constructor
    · intro h l hl
      cases l with
      | nil=>simp at hl
      | cons x l=>exact (ih (push x ρ)).mp (h x) l (by simpa using hl)
    · intro h x
      apply (ih _).mpr
      intro l hl
      exact h (x::l) (by simp [hl])

def capEx (j:Nat):Nat→DFormula→DFormula
  | 0,f=>f
  | k+1,f=>dexBelow (.succ (.var j)) (capEx (j+1) k f)

theorem capEx_eval (j k:Nat) (f:DFormula) (ρ:A.Env):
    feval E ρ (capEx j k f)↔∃l:List A.α,l.length=k∧
      (∀x∈l,leP A x (ρ j))∧feval E (assign A ρ l) f:=by
  induction k generalizing j ρ with
  | zero=>
    constructor
    · intro h;exact ⟨[],rfl,fun x hx=>False.elim (by simpa using hx),h⟩
    · rintro ⟨l,hl,_,h⟩
      have h0:l=[]:=List.length_eq_zero_iff.mp hl
      subst l;exact h
  | succ k ih=>
    unfold capEx
    rw [Arithmetic.dexBelow_eval E H]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨l,hl,hb,he⟩:=(ih (j+1) (push x ρ)).mp h
      refine ⟨x::l,by simp [hl],?_,he⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (lt_succ_le A C0 _ _).mp hx
      · exact hb y hy
    · rintro ⟨l,hl,hb,he⟩
      cases l with
      | nil=>simp at hl
      | cons x l=>
        refine ⟨x,(lt_succ_le A C0 _ _).mpr (hb x (by simp)),?_⟩
        apply (ih (j+1) (push x ρ)).mpr
        exact ⟨l,by simpa using hl,fun y hy=>hb y (List.mem_cons_of_mem _ hy),he⟩

def zeroTailMap (k:Nat):TS := fun i=>if i<k then .var i else .zero
def counterGuard (k:Nat) (f:DFormula):DFormula :=
  capEx 0 k (.neg (substF (zeroTailMap k) f))

def paidCap {f:DFormula} (p:Paid f) (j k:Nat):Paid (capEx j k f) :=
  match k with
  | 0=>p
  | k+1=>.ex _ (paidCap p (j+1) k)

def paidCounter {f:DFormula} (p:Paid f) (k:Nat):Paid (counterGuard k f) :=
  paidCap (.neg (.subst _ p)) 0 k

theorem tail_env (l:List A.α) (K:A.α):
    Arithmetic.envT E (assign A (push K (fun _=>A.zero)) l) (zeroTailMap l.length)=
      assign A (fun _=>A.zero) l := by
  funext i
  by_cases hi:i<l.length
  · have he:=assign_inner A (push K (fun _=>A.zero)) (fun _=>A.zero) l i hi
    simp only [Arithmetic.envT,zeroTailMap,if_pos hi,Arithmetic.teval]
    exact he
  · simp only [Arithmetic.envT,zeroTailMap,if_neg hi,Arithmetic.teval]
    have ht:=assign_tail A (fun _=>A.zero) l (i-l.length)
    rw [show l.length+(i-l.length)=i by omega] at ht
    exact ht.symm

include P in
theorem counter_eval (k:Nat) (f:DFormula) (K:A.α):
    Violates A (counterGuard k f) K↔∃l:List A.α,l.length=k∧(∀x∈l,leP A x K)∧
      ¬feval A (assign A (fun _=>A.zero) l) f:=by
  unfold Violates counterGuard
  rw [←feval_expanded A C0,capEx_eval A P]
  have h (l:List A.α) (hl:l.length=k):
      feval E (assign A (push K (fun _=>A.zero)) l) (.neg (substF (zeroTailMap k) f))↔
      ¬feval A (assign A (fun _=>A.zero) l) f := by
    change (¬feval E _ (substF (zeroTailMap k) f))↔_
    rw [Arithmetic.substF_eval,←hl,tail_env A P,feval_expanded A C0]
  constructor
  · rintro ⟨l,hl,hb,hn⟩;exact ⟨l,hl,hb,(h l hl).mp hn⟩
  · rintro ⟨l,hl,hb,hn⟩;exact ⟨l,hl,hb,(h l hl).mpr hn⟩

include P in
theorem finite_bound (l:List A.α):∃K:A.α,∀x∈l,leP A x K := by
  induction l with
  | nil=>exact ⟨A.zero,fun x hx=>False.elim (by simpa using hx)⟩
  | cons x l ih=>
    obtain ⟨K,hK⟩:=ih
    refine ⟨A.add x K,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact add_ge_left A _ _
    · exact ATG.PAResearch.L2525.le_trans A C0 _ _ _ (hK y hy) (add_ge_right A C0 _ _)

include P in
theorem universal_iff_noCounter (k:Nat) (f:DFormula):
    feval A (fun _=>A.zero) (allK k f)↔NoViolation A (counterGuard k f) := by
  rw [allK_eval]
  constructor
  · intro h K hbad
    obtain ⟨l,hl,_,hn⟩:=(counter_eval A P k f K).mp hbad
    exact hn (h l hl)
  · intro h l hl
    classical
    by_contra hn
    obtain ⟨K,hK⟩:=finite_bound A P l
    exact h K ((counter_eval A P k f K).mpr ⟨l,hl,hK,hn⟩)

-- A single positive PA model satisfies every standard true universal closure
-- of every literal paid matrix, in particular every ordinary pure bounded
-- (Delta0) PA matrix with any finite number of universal quantifiers.
theorem all_paid_universals_positive (h:PaidEscape):
    ∃M:Arithmetic.{0},ModelsPA M∧(∀k f,Nonempty (Paid f)→
      feval StandardNat (fun _=>(0:Nat)) (allK k f)→
      feval M (fun _=>M.zero) (allK k f))∧∃ρ:M.Env,feval M ρ PA_TDec := by
  obtain ⟨M,PM,hg,ρ,hp⟩:=all_guards_positive h
  refine ⟨M,PM,?_,ρ,hp⟩
  rintro k f ⟨pf⟩ hs
  have hstd:NoViolation StandardNat (counterGuard k f):=
    (universal_iff_noCounter StandardNat StandardNat_PA k f).mp hs
  exact (universal_iff_noCounter M PM k f).mpr (hg ⟨counterGuard k f,⟨⟨paidCounter pf k⟩,hstd⟩⟩)

#print axioms assign_tail
#print axioms assign_inner
#print axioms allK_eval
#print axioms capEx_eval
#print axioms counter_eval
#print axioms universal_iff_noCounter
#print axioms all_paid_universals_positive
end ATG.PAResearch.L2613

-- EXACT SOURCE: research/atg/continuation/C2609_C2616/L2613/PurePi12613.lean
namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597
open Arithmetic (feval)

-- Pure bounded arithmetic syntax in the language 0,S,+,×,= and definable
-- order; ordinary Delta0 formulas using < bounds are represented directly.
-- <= bounded quantifiers are encoded using successor of the bound.
inductive PureBounded : DFormula→Type
  | eq (s t:PATerm):PureBounded (.eq s t)
  | lt (s t:PATerm):PureBounded (dlt s t)
  | le (s t:PATerm):PureBounded (dle s t)
  | neg {f}:PureBounded f→PureBounded (.neg f)
  | imp {f g}:PureBounded f→PureBounded g→PureBounded (.imp f g)
  | and {f g}:PureBounded f→PureBounded g→PureBounded (dand f g)
  | or {f g}:PureBounded f→PureBounded g→PureBounded (dor f g)
  | all (t:PATerm) {f}:PureBounded f→PureBounded (dallBelow t f)
  | ex (t:PATerm) {f}:PureBounded f→PureBounded (dexBelow t f)

def purePaid {f:DFormula}:PureBounded f→Paid f
  | .eq s t=>.eq s t
  | .lt s t=>.lt s t
  | .le s t=>.le s t
  | .neg p=>.neg (purePaid p)
  | .imp p q=>.imp (purePaid p) (purePaid q)
  | .and p q=>.and (purePaid p) (purePaid q)
  | .or p q=>.or (purePaid p) (purePaid q)
  | .all t p=>.all t (purePaid p)
  | .ex t p=>.ex t (purePaid p)

-- The precise standard-true Pi1 family, literally universal closures of
-- pure bounded matrices. We permit extra free slots evaluated at zero,
-- which includes all closed Pi1 sentences and harmless constant-zero
-- instances of formulas with free slots.
def TruePi1Model (M:Arithmetic):Prop :=
  ∀k f,Nonempty (PureBounded f)→
    feval StandardNat (fun _=>(0:Nat)) (allK k f)→
    feval M (fun _=>M.zero) (allK k f)

theorem actual_truePi1_positive (h:PaidEscape):
    ∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec := by
  obtain ⟨M,PM,hg,ρ,hp⟩:=all_paid_universals_positive h
  exact ⟨M,PM,fun k f ⟨pf⟩ hs=>hg k f ⟨purePaid pf⟩ hs,ρ,hp⟩

theorem actual_truePi1_pair (hneg:¬PNP.Complexity.PeqNP) (h:PaidEscape):
    (∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec)∧
    (∃N:Arithmetic.{0},ModelsPA N∧TruePi1Model N∧∃ρ:N.Env,¬feval N ρ PA_TDec) := by
  refine ⟨actual_truePi1_positive h,⟨StandardNat,StandardNat_PA,?_,(fun _=>(0:Nat)),?_⟩⟩
  · exact fun _ _ _ h=>h
  · exact fun hp=>hneg ((standard_named_PeqNP (fun _=>(0:Nat))).mp hp)

#print axioms purePaid
#print axioms actual_truePi1_positive
#print axioms actual_truePi1_pair
end ATG.PAResearch.L2613

-- EXACT SOURCE: research/atg/continuation/C2609_C2616/L2613/EscapeExact2613.lean
namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597
open Arithmetic (feval push)
set_option maxHeartbeats 1000000

def TruePaidUniversalModel (M:Arithmetic):Prop :=
  ∀k f,Nonempty (Paid f)→feval StandardNat (fun _=>(0:Nat)) (allK k f)→
    feval M (fun _=>M.zero) (allK k f)

def defaultMap : TS := fun i=>if i=0 then .var 0 else .var 1
def paidCoverageSentenceBody (f:DFormula):DFormula :=
  substF defaultMap (.imp f windowD)

def paidCoverageBody {f:DFormula} (p:Paid f):Paid (paidCoverageSentenceBody f) :=
  .subst _ (.imp p paidWindow)

theorem coverage_body_eval (A:Arithmetic) (P:ModelsPA A) (f:DFormula) (K B:A.α):
    feval A (assign A (fun _=>A.zero) [K,B]) (paidCoverageSentenceBody f)↔
      (feval A (windowEnv A B K) f→Covers A P K B) := by
  unfold paidCoverageSentenceBody
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT A (assign A (fun _=>A.zero) [K,B]) defaultMap=windowEnv A B K:=by
    funext i;cases i <;> rfl
  rw [he]
  change (feval A (windowEnv A B K) f→feval A (windowEnv A B K) windowD)↔_
  rw [←feval_expanded A (core_of_literal_PA A P) (windowEnv A B K) windowD,window_eval A P]

theorem coverage_sentence_eval (A:Arithmetic) (P:ModelsPA A) (f:DFormula):
    feval A (fun _=>A.zero) (allK 2 (paidCoverageSentenceBody f))↔
      ∀K B,feval A (windowEnv A B K) f→Covers A P K B := by
  rw [allK_eval]
  constructor
  · intro h K B
    exact (coverage_body_eval A P f K B).mp (h [K,B] rfl)
  · intro h l hl
    rcases l with _|⟨K,l⟩
    · simp at hl
    rcases l with _|⟨B,l⟩
    · simp at hl
    have h0:l=[]:=by simp at hl;exact hl
    subst l
    exact (coverage_body_eval A P f K B).mpr (h K B)

-- Precise strength of the repaired hypothesis: not yet a characterization for
-- bare PA, but exact for the true-universal finite-test extension.
theorem paid_escape_exact :
    PaidEscape↔∃M:Arithmetic.{0},ModelsPA M∧TruePaidUniversalModel M∧∃ρ:M.Env,feval M ρ PA_TDec := by
  constructor
  · exact all_paid_universals_positive
  · rintro ⟨M,PM,hU,ρ,hD⟩ f ⟨pf⟩ ht
    classical
    by_contra hs
    have hstd:∀K B,feval StandardNat (windowEnv StandardNat B K) f→
        Covers StandardNat StandardNat_PA K B:=by
      intro K B hf
      by_contra hc
      obtain ⟨e,d,he,hd,hp,h⟩:=(standard_not_covers_iff K B).mp hc
      exact hs ⟨K,B,e,d,hf,he,hd,hp,h⟩
    have hsent:feval StandardNat (fun _=>(0:Nat)) (allK 2 (paidCoverageSentenceBody f)):=
      (coverage_sentence_eval StandardNat StandardNat_PA f).mpr hstd
    have hM:=hU 2 (paidCoverageSentenceBody f) ⟨paidCoverageBody pf⟩ hsent
    have hcM:∀K B,feval M (windowEnv M B K) f→Covers M PM K B:=
      (coverage_sentence_eval M PM f).mp hM
    have hneg:¬feval M ρ PA_TDec:=(negative_iff_uniform_windows M PM ρ).mpr (fun K=>by
      obtain ⟨B,hB,_⟩:=ht M PM K
      exact ⟨B,hcM K B hB⟩)
    exact hneg hD

#print axioms coverage_body_eval
#print axioms coverage_sentence_eval
#print axioms paid_escape_exact
end ATG.PAResearch.L2613

-- EXACT SOURCE: research/atg/continuation/C2617_C2624/L2621/SigmaBad2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval)
set_option maxHeartbeats 2000000

def sigma_rawCheck : Sigma rawCheckD :=sigma_checkerGraph _ _ _
def sigma_terminalCheck (v:Bool):Sigma (terminalCheckD v):=sigma_checkerGraph _ _ _
def sigma_markCheck : Sigma markCheckD :=sigma_checkerGraph _ _ _

def sigma_rawScanChild : Sigma rawScanChild :=sigma_subst _ sigma_rawCheck
def sigma_satScan : Sigma satScanD :=
  sigma_ex (sigma_ex (sigma_and (sigma_and (sigma_len _ _) (sigma_powAt _ _ _))
    (sigma_subst _ (sigma_scanGraph sigma_rawScanChild))))

def sigma_scanAt {f:DFormula} (hf:Sigma f) (o count:PATerm) (params:TS):Sigma (scanAt f o count params):=
  sigma_subst _ (sigma_scanGraph hf)

def sigma_termScanChild (v:Bool):Sigma (termScanChild v):=sigma_subst _ (sigma_terminalCheck v)
def sigma_scanZ (v:Bool):Sigma (scanZ v):=sigma_scanAt (sigma_termScanChild v) _ _ _
def sigma_scanT (v:Bool):Sigma (scanT v):=sigma_scanAt (sigma_scanZ v) _ _ _
def sigma_scanB (v:Bool):Sigma (scanB v):=sigma_scanAt (sigma_scanT v) _ _ _
def sigma_scanQ (v:Bool):Sigma (scanQ v):=sigma_scanAt (sigma_scanB v) _ _ _

def sigma_nonzeroTerminal (v:Bool):Sigma (nonzeroTerminalD v):=
  sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_and
    (sigma_and (sigma_and (sigma_len _ _) (sigma_len _ _))
      (sigma_and (sigma_powAt _ _ _) (sigma_and (sbEq _ _) (sigma_powAt _ _ _))))
    (sigma_subst _ (sigma_scanQ v)))))))

def sigma_terminalScan (v:Bool):Sigma (terminalScanD v):=
  sigma_or (sigma_and (sbEq _ _) (sbEq _ _))
    (sigma_and (sigma_of_bounded (.neg (.eq _ _))) (sigma_nonzeroTerminal v))

def bounded_bit1 (i:Nat):Bounded (bitD1 i):=.eq _ _

def sigma_bad : Sigma badD :=
  sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_and
    (sigma_and (sigma_and (sigma_subst _ sigma_markCheck) (sigma_subst _ sigma_satScan))
      (sigma_and (sigma_subst _ (sigma_terminalScan true)) (sigma_subst _ (sigma_terminalScan false))))
    (sigma_bool_bounded _ (.and (bounded_bit1 _)
      (.neg (.or (.and (bounded_bit1 _) (bounded_bit1 _))
        (.and (bounded_bit1 _) (.neg (bounded_bit1 _)))))))))))

-- The actual historical deterministic Bad Boolean graph has a literal
-- existential-bounded matrix normalization in every genuine PA model.
theorem actual_bad_sigma1 (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env):
    feval A ρ badD↔∃w,feval A (Arithmetic.push w ρ) sigma_bad.matrix :=
  sigma_bad.exact A P ρ

#print axioms sigma_satScan
#print axioms sigma_terminalScan
#print axioms sigma_bad
#print axioms actual_bad_sigma1
end ATG.PAResearch.L2621

-- EXACT SOURCE: research/atg/continuation/C2617_C2624/L2621/BadDelta2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval)
set_option maxHeartbeats 1200000

def verdictMap (v:Bool):TS
  | 0=>if v then .succ .zero else .zero
  | 1=>.var 0
  | 2=>.var 1
  | _=>.var 2

def actualVerdictD (v:Bool):DFormula :=substF (verdictMap v) badD
def sigma_verdict (v:Bool):Sigma (actualVerdictD v):=sigma_subst _ sigma_bad

variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0

theorem actual_verdict_eval (v:Bool) (ρ:A.Env):
    feval A ρ (actualVerdictD v)↔
      if v then NumericBad A P (ρ 0) (ρ 1) (ρ 2) else ¬NumericBad A P (ρ 0) (ρ 1) (ρ 2):=by
  rw [←feval_expanded A C0]
  unfold actualVerdictD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ (verdictMap v)=badEnv A (if v then oneA A else A.zero) (ρ 0) (ρ 1) (ρ 2):=by
    funext i;rcases i with _|_|_|i <;> cases v <;> rfl
  rw [he,badD_eval A P]
  cases v
  · change BoolRel A A.zero _↔¬_
    constructor
    · rintro (⟨_,hz⟩|⟨h,_⟩)
      · exact False.elim ((C0).noZero A.zero hz.symm)
      · exact h
    · intro h;exact Or.inr ⟨h,rfl⟩
  · change BoolRel A (oneA A) _↔_
    constructor
    · intro h;exact (boolRel_one A P _ _ h).mp rfl
    · intro h;exact Or.inl ⟨h,rfl⟩

-- Literal Sigma1 positive AND negative graph in all genuine PA models.
-- One bounded matrix for each output; no reliance on a standard equivalence.
theorem actual_numericBad_sigma1 (ρ:A.Env):
    NumericBad A P (ρ 0) (ρ 1) (ρ 2)↔
      ∃w,feval A (Arithmetic.push w ρ) (sigma_verdict true).matrix :=
  ((actual_verdict_eval A P true ρ).symm).trans ((sigma_verdict true).exact A P ρ)

theorem actual_numericGood_sigma1 (ρ:A.Env):
    ¬NumericBad A P (ρ 0) (ρ 1) (ρ 2)↔
      ∃w,feval A (Arithmetic.push w ρ) (sigma_verdict false).matrix :=
  ((actual_verdict_eval A P false ρ).symm).trans ((sigma_verdict false).exact A P ρ)

#print axioms sigma_verdict
#print axioms actual_verdict_eval
#print axioms actual_numericBad_sigma1
#print axioms actual_numericGood_sigma1
end ATG.PAResearch.L2621

-- EXACT SOURCE: research/atg/continuation/C2617_C2624/L2621/LeastDelta2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589
open Arithmetic (feval push)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0}) (P:ModelsPA A)

theorem failure_anyPA (ρ:A.Env):
    feval A ρ failureD↔NumericBad A P (ρ 1) (ρ 2) (ρ 0):=by
  let C:=core_of_literal_PA A P
  let E:=expanded A C
  rw [←feval_expanded A C]
  unfold failureD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ failureMap=badEnv A (oneA A) (ρ 1) (ρ 2) (ρ 0):=by
    funext i;rcases i with _|_|_|i <;> rfl
  rw [he,badD_eval A P]
  constructor
  · intro h;exact (boolRel_one A P _ _ h).mp rfl
  · intro h;exact Or.inl ⟨h,rfl⟩

def failurePerm : TS
  | 0=>.var 1
  | 1=>.var 2
  | _=>.var 0

def sigma_not_failure : Sigma (.neg failureD):=
  sigma_equiv (sigma_subst failurePerm (sigma_verdict false)) (fun A P ρ=>by
    change (¬feval A ρ failureD)↔_
    rw [failure_anyPA A P,Arithmetic.substF_eval,actual_verdict_eval A P]
    rfl)

def delta_failure : Delta failureD :=
  ⟨sigma_subst failureMap sigma_bad,sigma_not_failure⟩

def delta_rowWindow : Delta rowWindowD :=
  delta_dall (.var 2) (delta_imp (delta_bounded (.le _ _))
    (delta_dex (.var 1) (delta_subst _ delta_failure)))
def delta_window : Delta windowD :=delta_dall _ (delta_subst _ delta_rowWindow)
def delta_prefix : Delta windowPrefixD :=delta_dall _ (delta_neg (delta_subst _ delta_window))
def delta_least : Delta leastWindowD :=delta_and delta_window delta_prefix

-- Actual matrix syntax now contains no substitution constructors, no
-- arbitrary paid predicate atom, and no unbounded universal quantifier.
noncomputable def literalBadMatrix : LiteralBounded sigma_bad.matrix :=
  normalizeBounded sigma_bad.bounded
noncomputable def literalLeastMatrix : LiteralBounded delta_least.yes.matrix :=
  normalizeBounded delta_least.yes.bounded
noncomputable def literalNotLeastMatrix : LiteralBounded delta_least.no.matrix :=
  normalizeBounded delta_least.no.bounded

include P in
theorem actual_least_sigma1 (ρ:A.Env):
    feval A ρ leastWindowD↔∃w,feval A (push w ρ) delta_least.yes.matrix :=
  delta_least.yes.exact A P ρ

include P in
theorem actual_least_complement_sigma1 (ρ:A.Env):
    ¬feval A ρ leastWindowD↔∃w,feval A (push w ρ) delta_least.no.matrix :=
  delta_least.no.exact A P ρ

#print axioms delta_failure
#print axioms delta_least
#print axioms literalBadMatrix
#print axioms literalLeastMatrix
#print axioms actual_least_sigma1
#print axioms actual_least_complement_sigma1
end ATG.PAResearch.L2621

-- EXACT SOURCE: research/atg/continuation/C2617_C2624/L2621/Pi1Exact2621.lean
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597 ATG.PAResearch.L2613
open Arithmetic (feval push)
set_option maxHeartbeats 1500000

-- Every paid finite-test matrix is genuinely Delta1 over pure arithmetic
-- in arbitrary PA models, using the actual native Bad dual certificate.
def delta_paid {f:DFormula} (h:Paid f):Delta f :=
  match h with
  | .eq a b=>delta_bounded (.eq a b)
  | .lt a b=>delta_bounded (.lt a b)
  | .le a b=>delta_bounded (.le a b)
  | .bad=>delta_failure
  | .neg p=>delta_neg (delta_paid p)
  | .imp p q=>delta_imp (delta_paid p) (delta_paid q)
  | .and p q=>delta_and (delta_paid p) (delta_paid q)
  | .or p q=>delta_or (delta_paid p) (delta_paid q)
  | .subst s p=>delta_subst s (delta_paid p)
  | .all t p=>delta_dall t (delta_paid p)
  | .ex t p=>delta_dex t (delta_paid p)

def toPureBounded {f:DFormula} (p:LiteralBounded f):PureBounded f :=
  match p with
  | .eq a b=>.eq a b
  | .lt a b=>.lt a b
  | .le a b=>.le a b
  | .neg p=>.neg (toPureBounded p)
  | .imp p q=>.imp (toPureBounded p) (toPureBounded q)
  | .and p q=>.and (toPureBounded p) (toPureBounded q)
  | .or p q=>.or (toPureBounded p) (toPureBounded q)
  | .all t p=>.all t (toPureBounded p)
  | .ex t p=>.ex t (toPureBounded p)

theorem allK_inner (k:Nat) (f:DFormula):allK k (.all f)=allK (k+1) f:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [allK,ih]

-- Replaces a paid universal closure by a pure Pi1 formula, adding the
-- universal certificate variable for the computation of a counterexample.
theorem universal_paid_to_pi1 (A:Arithmetic.{0}) (P:ModelsPA A) (k:Nat)
    {f:DFormula} (p:Paid f) (ρ:A.Env):
    feval A ρ (allK k f)↔feval A ρ (allK (k+1) (.neg (delta_paid p).no.matrix)) := by
  have hb (η:A.Env):feval A η f↔feval A η (.all (.neg (delta_paid p).no.matrix)) := by
    have h:=((delta_paid p).no.exact A P η)
    change (¬feval A η f)↔(∃w,feval A (push w η) (delta_paid p).no.matrix) at h
    change feval A η f↔∀w,¬feval A (push w η) (delta_paid p).no.matrix
    classical
    constructor
    · intro hp w hw;exact (h.mpr ⟨w,hw⟩) hp
    · intro hw;by_contra hn
      obtain ⟨w,he⟩:=h.mp hn
      exact hw w he
  rw [←allK_inner,allK_eval,allK_eval]
  exact forall_congr' (fun l=>imp_congr Iff.rfl (hb (assign A ρ l)))

theorem purePi1_iff_paidUniversal (M:Arithmetic.{0}) (PM:ModelsPA M):
    TruePi1Model M↔TruePaidUniversalModel M:=by
  constructor
  · intro h k f ⟨pf⟩ hs
    let mat:=(delta_paid pf).no.matrix
    have pm:PureBounded (.neg mat):=.neg (toPureBounded (normalizeBounded (delta_paid pf).no.bounded))
    have hstd:feval StandardNat (fun _=>(0:Nat)) (allK (k+1) (.neg mat)):=
      (universal_paid_to_pi1 StandardNat StandardNat_PA k pf _).mp hs
    exact (universal_paid_to_pi1 M PM k pf _).mpr (h (k+1) (.neg mat) ⟨pm⟩ hstd)
  · intro h k f ⟨pf⟩ hs
    exact h k f ⟨purePaid pf⟩ hs

-- The exact strength of repaired escape is now the pure true-Pi1 extension,
-- not an additional uncharacterized language with an oracle truth predicate.
theorem paid_escape_truePi1_exact :
    PaidEscape↔∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec := by
  constructor
  · exact actual_truePi1_positive
  · rintro ⟨M,PM,hπ,ρ,hD⟩
    exact paid_escape_exact.mpr ⟨M,PM,(purePi1_iff_paidUniversal M PM).mp hπ,ρ,hD⟩

#print axioms delta_paid
#print axioms toPureBounded
#print axioms universal_paid_to_pi1
#print axioms purePi1_iff_paidUniversal
#print axioms paid_escape_truePi1_exact
end ATG.PAResearch.L2621

-- EXACT SOURCE: research/atg/continuation/C2625_C2632/L2629/SigmaMajorant2629.lean
namespace ATG.PAResearch.L2629
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589 ATG.PAResearch.L2597 ATG.PAResearch.L2613 ATG.PAResearch.L2621
open Arithmetic (feval push)
set_option maxHeartbeats 1500000

-- Semantic expression of a PA-provably total Sigma1 counterexample
-- majorant, with correctness only in standard arithmetic.
def SigmaMajorant : Prop :=
  ∃ f:DFormula, Nonempty (ATG.PAResearch.L2621.Sigma f) ∧ ModelTotal f ∧
    ∀K B:Nat,feval StandardNat (windowEnv StandardNat B K) f→Covers StandardNat StandardNat_PA K B

def closedPair (A:Arithmetic) (B K:A.α):A.Env := push B (push K (fun _=>A.zero))
def windowTail : TS
  | 0=>.var 0
  | _=>.var 1

theorem windowTail_eval (A:Arithmetic) (B K:A.α):
    Arithmetic.envT A (closedPair A B K) windowTail=windowEnv A B K:=by
  funext i;cases i <;> rfl

def badMajorant {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f):
    ATG.PAResearch.L2621.Sigma (dand (substF windowTail f) (.neg (substF windowTail windowD))) :=
  sigma_and (sigma_subst windowTail s) (sigma_subst windowTail delta_window.no)

theorem badMajorant_eval (M:Arithmetic.{0}) (PM:ModelsPA M) {f:DFormula}
    (s:ATG.PAResearch.L2621.Sigma f) (B K:M.α):
    (∃w,feval M (push w (closedPair M B K)) (badMajorant s).matrix) ↔
      feval M (windowEnv M B K) f ∧ ¬Covers M PM K B := by
  rw [←(badMajorant s).exact M PM]
  simp only [Arithmetic.dand_eval, Arithmetic.substF_eval,windowTail_eval]
  rw [←feval_expanded M (core_of_literal_PA M PM) (windowEnv M B K) windowD,window_eval M PM]

-- A true Pi1 model transfers standard covering correctness of ANY
-- literal Sigma1 graph, no syntactic Paid restriction.
theorem sigma_majorant_transfer {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f)
    (hstd:∀K B:Nat,feval StandardNat (windowEnv StandardNat B K) f→Covers StandardNat StandardNat_PA K B)
    (M:Arithmetic.{0}) (PM:ModelsPA M) (hπ:TruePi1Model M) (K B:M.α)
    (hg:feval M (windowEnv M B K) f):Covers M PM K B:=by
  classical
  let mat:=(badMajorant s).matrix
  have hb:PureBounded (.neg mat):=.neg (toPureBounded (normalizeBounded (badMajorant s).bounded))
  have hn:feval StandardNat (fun _=>(0:Nat)) (allK 3 (.neg mat)):=by
    change ∀k b w:Nat, ¬feval StandardNat (push w (closedPair StandardNat b k)) mat
    intro k b w hw
    obtain ⟨hf,hnot⟩:=(badMajorant_eval StandardNat StandardNat_PA s b k).mp ⟨w,hw⟩
    exact hnot (hstd k b hf)
  have htransfer:=hπ 3 (.neg mat) ⟨hb⟩ hn
  change ∀k b w:M.α, ¬feval M (push w (closedPair M b k)) mat at htransfer
  by_contra hc
  obtain ⟨w,hw⟩:=(badMajorant_eval M PM s B K).mpr ⟨hg,hc⟩
  exact htransfer K B w hw

theorem sigma_majorant_excludes_truePi1_positive (h:SigmaMajorant) :
    ¬ (∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec) :=by
  rintro ⟨M,PM,hπ,ρ,hD⟩
  obtain ⟨f,⟨s⟩,ht,hstd⟩:=h
  have hcov:∀K,∃B,Covers M PM K B:=by
    intro K
    obtain ⟨B,hg,_⟩:=ht M PM K
    exact ⟨B,sigma_majorant_transfer s hstd M PM hπ K B hg⟩
  exact ((negative_iff_uniform_windows M PM ρ).mpr hcov) hD

theorem sigma_majorant_of_no_escape (h:¬PaidEscape):SigmaMajorant:=by
  classical
  by_contra hn
  apply h
  intro f ⟨p⟩ ht
  by_contra he
  apply hn
  refine ⟨f,⟨(delta_paid p).yes⟩,ht,?_⟩
  intro K B hg
  by_contra hc
  obtain ⟨e,d,hed,hdd,hpos,hbad⟩:= (standard_not_covers_iff K B).mp hc
  exact he ⟨K,B,e,d,hg,hed,hdd,hpos,hbad⟩

theorem purePi1_positive_iff_no_sigma_majorant :
    (∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec) ↔ ¬ SigmaMajorant :=by
  constructor
  · intro hp hm;exact sigma_majorant_excludes_truePi1_positive hm hp
  · intro hn
    apply paid_escape_truePi1_exact.mp
    by_contra h
    exact hn (sigma_majorant_of_no_escape h)

#print axioms badMajorant_eval
#print axioms sigma_majorant_transfer
#print axioms sigma_majorant_excludes_truePi1_positive
#print axioms sigma_majorant_of_no_escape
#print axioms purePi1_positive_iff_no_sigma_majorant
end ATG.PAResearch.L2629

-- EXACT SOURCE: research/atg/continuation/C2625_C2632/L2629/TailMajorant2629.lean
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

-- EXACT SOURCE: research/atg/continuation/C2633_C2640/L2637/DenseBarrier2637.lean
namespace ATG.PAResearch.L2637
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2581 ATG.PAResearch.L2589 ATG.PAResearch.L2613 ATG.PAResearch.L2621 ATG.PAResearch.L2629
open Arithmetic (feval push teval)
set_option maxHeartbeats 1500000

-- Elementary double-exponential numerical input cutoff:
-- B=2^(2^(a*K+b)+1), with actual arbitrary-PA power graphs.
def denseBoundD (a b:Nat):DFormula :=
  .ex (dand (powAt (numT 2) (.add (.mul (numT a) (.var 2)) (numT b)) (.var 0))
            (powAt (numT 2) (.succ (.var 0)) (.var 1)))

def denseBound_sigma (a b:Nat):ATG.PAResearch.L2621.Sigma (denseBoundD a b):=
  sigma_ex (sigma_and (sigma_powAt _ _ _) (sigma_powAt _ _ _))

theorem denseBound_eval (A:Arithmetic.{0}) (P:ModelsPA A) (a b:Nat) (B K:A.α):
    feval A (windowEnv A B K) (denseBoundD a b) ↔
      ∃n,PowGraph A P (teval A (fun _=>A.zero) (numT 2))
          (A.add (A.mul (teval A (fun _=>A.zero) (numT a)) K)
                        (teval A (fun _=>A.zero) (numT b))) n ∧
         PowGraph A P (teval A (fun _=>A.zero) (numT 2)) (A.succ n) B:=by
  unfold denseBoundD
  change (∃n,feval A (push n (windowEnv A B K)) (dand _ _))↔_
  apply exists_congr
  intro n
  rw [Arithmetic.dand_eval,powAt_eval A P,powAt_eval A P]
  change (PowGraph A P (teval A (push n (windowEnv A B K)) (numT 2))
      (A.add (A.mul (teval A (push n (windowEnv A B K)) (numT a)) K)
                      (teval A (push n (windowEnv A B K)) (numT b))) n ∧
     PowGraph A P (teval A (push n (windowEnv A B K)) (numT 2)) (A.succ n) B) ↔ _
  rw [numT_constant A (push n (windowEnv A B K)) (fun _=>A.zero) 2,
      numT_constant A (push n (windowEnv A B K)) (fun _=>A.zero) a,
      numT_constant A (push n (windowEnv A B K)) (fun _=>A.zero) b]

theorem denseBound_total (a b:Nat):ModelTotal (denseBoundD a b):=by
  intro A P K
  let two:=teval A (fun _=>A.zero) (numT 2)
  let exp:=A.add (A.mul (teval A (fun _=>A.zero) (numT a)) K) (teval A (fun _=>A.zero) (numT b))
  obtain ⟨n,hn,hnU⟩:=pow_graph_total_unique A P two exp
  obtain ⟨B,hB,hBU⟩:=pow_graph_total_unique A P two (A.succ n)
  refine ⟨B,(denseBound_eval A P a b B K).mpr ⟨n,hn,hB⟩,?_⟩
  intro B' h
  obtain ⟨n',hn',hB'⟩:=(denseBound_eval A P a b B' K).mp h
  have he:n'=n:=hnU n' hn'
  subst n'
  exact hBU B' hB'

-- Standard closed-graph arithmetic exponentiation is ordinary natural power.
theorem power_standard (b k y:Nat):PowGraph StandardNat StandardNat_PA b k y↔y=b^k := by
  induction k generalizing y with
  | zero=>
    constructor
    · intro h;exact power_zero_graph StandardNat StandardNat_PA _ _ h
    · intro h
      obtain ⟨u,hu,_⟩:=pow_graph_total_unique StandardNat StandardNat_PA b (0:Nat)
      have hu':u=(1:Nat):=power_zero_graph StandardNat StandardNat_PA _ _ hu
      rw [hu'] at hu
      rw [h];exact hu
  | succ k ih=>
    constructor
    · intro h
      obtain ⟨u,hu,hy⟩:=power_next_graph StandardNat StandardNat_PA b k y h
      rw [hy,(ih u).mp hu]
      change b*b^k=b^(k+1)
      rw [Nat.pow_succ,Nat.mul_comm]
    · intro h
      obtain ⟨u,hu,_⟩:=pow_graph_total_unique StandardNat StandardNat_PA b (k+1)
      obtain ⟨v,hv,heu⟩:=power_next_graph StandardNat StandardNat_PA b k u hu
      rw [(ih v).mp hv] at heu
      have he:u=y:=by
        change u=b*b^k at heu
        rw [heu,h,Nat.pow_succ,Nat.mul_comm]
      exact he▸hu

theorem denseBound_standard (a b B K:Nat):
    feval StandardNat (windowEnv StandardNat B K) (denseBoundD a b) ↔ B=2^(2^(a*K+b)+1) := by
  rw [denseBound_eval StandardNat StandardNat_PA]
  simp only [numT_standard,power_standard]
  change (∃n:Nat,n=2^(a*K+b)∧B=2^(n+1))↔_
  constructor
  · rintro ⟨n,rfl,h⟩;exact h
  · intro h;exact ⟨_,rfl,h⟩

-- Standard coverage at the explicit elementary bound suffices; no
-- internal PA proof of external circuit hardness is assumed.
theorem dense_bound_excludes_truePi1 (a b:Nat)
    (h:∀K:Nat,Covers StandardNat StandardNat_PA K (2^(2^(a*K+b)+1))):
    ¬(∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec):=
  sigma_majorant_excludes_truePi1_positive
    ⟨denseBoundD a b,⟨denseBound_sigma a b⟩,denseBound_total a b,fun K B hg=>by
      rw [(denseBound_standard a b B K).mp hg];exact h K⟩

#print axioms denseBound_sigma
#print axioms denseBound_eval
#print axioms denseBound_total
#print axioms power_standard
#print axioms denseBound_standard
#print axioms dense_bound_excludes_truePi1
end ATG.PAResearch.L2637
