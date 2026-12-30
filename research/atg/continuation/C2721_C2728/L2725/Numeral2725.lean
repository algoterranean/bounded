import TraceHBL2717
namespace ATG.PAResearch.L2725
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

def succCodeT (u:PATerm):PATerm:=.add (.mul (PATerm.numeral 5) u) (PATerm.numeral 2)
def succCodeM (A:Arithmetic)(u:A.α):A.α:=A.add (A.mul (numM A 5) u) (numM A 2)
def oneT:PATerm:=.succ .zero

-- Historical term codes: code(0)=1, code(S t)=5 code(t)+2.
-- Environment [i,b,a,n,y]; bind u then fetch next exact code.
def numeralStepD:DFormula:=.ex (dand (dbeta (.var 3) (.var 2) (.var 1) (.var 0))
  (dbeta (.var 3) (.var 2) (.succ (.var 1)) (succCodeT (.var 0))))
-- Env [n,y], bind a,b then compare entire literal history.
def numeralD:DFormula:=.ex (.ex (dand (dbeta (.var 1) (.var 0) .zero oneT)
  (dand (dallBelow (.var 2) numeralStepD)
    (dbeta (.var 1) (.var 0) (.var 2) (.var 3)))))
def numeralSigma:Sigma numeralD:=sigma_ex (sigma_ex
  (sigma_and (sigma_beta _ _ _ _) (sigma_and
    (sigma_dall _ (sigma_ex (sigma_and (sigma_beta _ _ _ _) (sigma_beta _ _ _ _))))
      (sigma_beta _ _ _ _))))
def numeralAt (n y:PATerm):DFormula:=substF (args2 n y) numeralD
def numeralAtSigma (n y:PATerm):Sigma (numeralAt n y):=sigma_subst _ numeralSigma

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def NumSeq (n a b:A.α):Prop:=betaM A P a b A.zero=A.succ A.zero∧
  ∀i,ltP A i n→betaM A P a b (A.succ i)=succCodeM A (betaM A P a b i)
def NumRel (n y:A.α):Prop:=∃a b,NumSeq A P n a b∧y=betaM A P a b n

theorem numeralStepD_model (ρ:A.Env):feval A ρ numeralStepD↔
    betaM A P (ρ 2) (ρ 1) (A.succ (ρ 0))=succCodeM A (betaM A P (ρ 2) (ρ 1) (ρ 0)):=by
  change (∃u,feval A (push u ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P]
  change (∃u,u=betaM A P (ρ 2) (ρ 1) (ρ 0)∧
    succCodeM A u=betaM A P (ρ 2) (ρ 1) (A.succ (ρ 0)))↔_
  simp only [exists_eq_left,eq_comm]

theorem numeralD_model (ρ:A.Env):feval A ρ numeralD↔NumRel A P (ρ 0) (ρ 1):=by
  change (∃a b,feval A (push b (push a ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,pure_dall A P,numeralStepD_model A P]
  change (∃a b,A.succ A.zero=betaM A P a b A.zero∧
    (∀i,ltP A i (ρ 0)→betaM A P a b (A.succ i)=succCodeM A (betaM A P a b i))∧
    ρ 1=betaM A P a b (ρ 0))↔_
  simp only [NumRel,NumSeq,and_assoc,eq_comm]

theorem numeralAt_model (ρ:A.Env)(n y:PATerm):feval A ρ (numeralAt n y)↔
    NumRel A P (teval A ρ n) (teval A ρ y):=by
  rw [numeralAt,Arithmetic.substF_eval,numeralD_model]
  rfl

theorem numseq_exists (n:A.α):∃a b,NumSeq A P n a b:=by
  let p:DFormula:=.ex (numeralAt (.var 1) (.var 0))
  let ρ:A.Env:=fun _=>A.zero
  have hx (n:A.α):feval A (push n ρ) p↔∃a b,NumSeq A P n a b:=by
    change (∃y,feval A (push y (push n ρ)) (numeralAt (.var 1) (.var 0)))↔_
    simp only [numeralAt_model A P]
    change (∃y,NumRel A P n y)↔_
    constructor
    · rintro ⟨y,a,b,h,_⟩;exact ⟨a,b,h⟩
    · rintro ⟨a,b,h⟩;exact ⟨_,a,b,h,rfl⟩
  have hb:feval A (push A.zero ρ) p:=by
    obtain ⟨a,b,h⟩:=(expanded_beta A C).singleton (A.succ A.zero)
    exact (hx _).mpr ⟨a,b,h,fun i hi=>False.elim (not_lt_zero A C i hi)⟩
  have hs (n:A.α)(hn:feval A (push n ρ) p):feval A (push (A.succ n) ρ) p:=by
    obtain ⟨a,b,h0,hstep⟩:=(hx _).mp hn
    obtain ⟨r,s,hp,he⟩:=(expanded_beta A C).append a b n (succCodeM A (betaM A P a b n))
    apply (hx _).mpr
    refine ⟨r,s,(hp _ (zero_le A C _)).trans h0,?_⟩
    intro i hi
    rcases (lt_succ_cases A C _ _).mp hi with hlt|rfl
    · change betaM A P r s (A.succ i)=succCodeM A (betaM A P r s i)
      rw [show betaM A P r s (A.succ i)=betaM A P a b (A.succ i) from hp _ ((succ_le_lt A C _ _).mpr hlt),
        show betaM A P r s i=betaM A P a b i from hp _ (lt_le A _ _ hlt)]
      exact hstep _ hlt
    · change betaM A P r s (A.succ i)=succCodeM A (betaM A P a b i) at he
      rw [he,show betaM A P r s i=betaM A P a b i from hp _ (le_refl A C _)]
  exact (hx _).mp (P.2 p ρ hb hs n)

theorem numseq_unique {n a b r s:A.α}(h:NumSeq A P n a b)(h':NumSeq A P n r s):
    betaM A P a b n=betaM A P r s n:=
  histories_unique (expanded A C) (expanded_base A C) (expanded_induction A C)
    n a b r s (fun _ u=>succCodeM A u) (h.1.trans h'.1.symm) h.2 h'.2 n (le_refl A C _)

theorem numRel_total (n:A.α):∃y,NumRel A P n y∧∀y',NumRel A P n y'→y'=y:=by
  obtain ⟨a,b,h⟩:=numseq_exists A P n
  refine ⟨_,⟨a,b,h,rfl⟩,?_⟩
  rintro y' ⟨r,s,h',rfl⟩
  exact numseq_unique A P h' h

theorem numRel_zero (y:A.α):NumRel A P A.zero y↔y=A.succ A.zero:=by
  constructor
  · rintro ⟨a,b,h,rfl⟩;exact h.1
  · intro hy
    obtain ⟨a,b,h⟩:=numseq_exists A P A.zero
    exact ⟨a,b,h,hy.trans h.1.symm⟩

theorem numRel_succ (n z:A.α):NumRel A P (A.succ n) z↔
    ∃y,NumRel A P n y∧z=succCodeM A y:=by
  constructor
  · rintro ⟨a,b,h,rfl⟩
    exact ⟨_,⟨a,b,⟨h.1,fun i hi=>h.2 i (lt_trans A C _ _ _ hi (lt_self_succ A C n))⟩,rfl⟩,
      h.2 n (lt_self_succ A C n)⟩
  · rintro ⟨y,⟨a,b,ha,hy⟩,hez⟩
    obtain ⟨v,hv,hu⟩:=numRel_total A P (A.succ n)
    obtain ⟨r,s,hr,hvr⟩:=hv
    have hshort: NumSeq A P n r s:=⟨hr.1,fun i hi=>hr.2 i (lt_trans A C _ _ _ hi (lt_self_succ A C n))⟩
    have hy':betaM A P r s n=y:=(numseq_unique A P hshort ha).trans hy.symm
    have he:betaM A P r s (A.succ n)=succCodeM A y:=(hr.2 n (lt_self_succ A C n)).trans (congrArg (succCodeM A) hy')
    exact ⟨r,s,hr,hez.trans he.symm⟩

theorem numeralRel_standard (n y:Nat):NumRel StandardNat StandardNat_PA n y↔y=gnumTerm (PATerm.numeral n):=by
  induction n generalizing y with
  | zero=>exact numRel_zero _ _ _
  | succ n ih=>
    change NumRel StandardNat StandardNat_PA (StandardNat.succ n) y ↔ _
    rw [numRel_succ]
    simp only [ih,exists_eq_left]
    rfl

#print axioms numeralD_model
#print axioms numeralSigma
#print axioms numseq_exists
#print axioms numseq_unique
#print axioms numRel_total
#print axioms numRel_succ
#print axioms numeralRel_standard
end ATG.PAResearch.L2725
