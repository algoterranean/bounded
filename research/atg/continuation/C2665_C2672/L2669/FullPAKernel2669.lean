import Narrow2645
namespace ATG.PAResearch.L2669
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval teval push)
set_option maxHeartbeats 1000000

-- Capture-avoiding instantiation using the actual PA de Bruijn substitution.
def instMap (t:PATerm):TS
  | 0=>t
  | n+1=>.var n

def instAny (f:DFormula) (t:PATerm):DFormula:=substF (instMap t) f

theorem instAny_eval (A:Arithmetic) (f:DFormula) (t:PATerm) (ρ:A.Env):
    feval A ρ (instAny f t)↔feval A (push (teval A ρ t) ρ) f:=by
  unfold instAny
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT A ρ (instMap t)=push (teval A ρ t) ρ:=by
    funext i;cases i <;> rfl
  rw [he]

def nextMap : TS
  | 0=>.succ (.var 0)
  | n+1=>.var (n+1)

def inductionSentence (f:DFormula):DFormula :=
  .imp (dand (instAny f .zero) (.all (.imp f (substF nextMap f)))) (.all f)

theorem inductionSentence_valid (A:Arithmetic) (P:ModelsPA A) (f:DFormula) (ρ:A.Env):
    feval A ρ (inductionSentence f):=by
  unfold inductionSentence
  change feval A ρ (dand _ _)→∀x,feval A (push x ρ) f
  intro hh
  obtain ⟨hb,hs⟩:=(Arithmetic.dand_eval A _ _ _).mp hh
  have h0:feval A (push A.zero ρ) f:=(instAny_eval A f .zero ρ).mp hb
  have hstep (x:A.α) (hx:feval A (push x ρ) f):feval A (push (A.succ x) ρ) f:=by
    have h:feval A (push x ρ) (substF nextMap f):=hs x hx
    rw [Arithmetic.substF_eval] at h
    have he:Arithmetic.envT A (push x ρ) nextMap=push (A.succ x) ρ:=by
      funext i;cases i <;> rfl
    rwa [he] at h
  exact P.2 f ρ h0 hstep

def liftFormula (f:DFormula):DFormula:=substF (fun i=>.var (i+1)) f

theorem liftFormula_eval (A:Arithmetic) (f:DFormula) (x:A.α) (ρ:A.Env):
    feval A (push x ρ) (liftFormula f)↔feval A ρ f:=by
  unfold liftFormula
  rw [Arithmetic.substF_eval]
  rfl

-- Actual explicit finitary first-order PA candidate proof calculus:
-- includes induction, universal introduction/instantiation, quantifier
-- rules and equality substitution. Its soundness is proved below; no
-- completeness, PR Gödel checker or HBL derivability conditions claimed.
inductive PAProof : DFormula→Type where
  | ident (f:DFormula):PAProof (.imp f f)
  | k (f g:DFormula):PAProof (.imp f (.imp g f))
  | s (f g h:DFormula):PAProof (.imp (.imp f (.imp g h)) (.imp (.imp f g) (.imp f h)))
  | dn (f:DFormula):PAProof (.imp (.neg (.neg f)) f)
  | dn_intro (f:DFormula):PAProof (.imp f (.neg (.neg f)))
  | contra (f g:DFormula):PAProof (.imp f g)→PAProof (.imp (.neg g) (.neg f))
  | mp {f g:DFormula}:PAProof (.imp f g)→PAProof f→PAProof g
  | refl (t:PATerm):PAProof (.eq t t)
  | eq_sub (f:DFormula) (s t:PATerm):
      PAProof (.imp (.eq s t) (.imp (instAny f s) (instAny f t)))
  | peano (f:DFormula):f∈PeanoAxioms→PAProof f
  | induction (f:DFormula):PAProof (inductionSentence f)
  | all_intro {f:DFormula}:PAProof f→PAProof (.all f)
  | all_elim (f:DFormula) (t:PATerm):PAProof (.imp (.all f) (instAny f t))
  | all_distrib (f g:DFormula):PAProof (.imp (.all (.imp f g)) (.imp (.all f) (.all g)))
  | all_shift (f g:DFormula):PAProof (.imp (.all (.imp (liftFormula f) g)) (.imp f (.all g)))
  | ex_intro (f:DFormula) (t:PATerm):PAProof (.imp (instAny f t) (.ex f))
  | ex_dual (f:DFormula):PAProof (.imp (.neg (.all (.neg f))) (.ex f))
  | ex_dual_rev (f:DFormula):PAProof (.imp (.ex f) (.neg (.all (.neg f))))

theorem paProof_sound (A:Arithmetic) (P:ModelsPA A):
    ∀{f:DFormula},PAProof f→∀ρ:A.Env,feval A ρ f
  | _,.ident _,_=>fun h=>h
  | _,.k _ _,_=>fun h _=>h
  | _,.s _ _ _,_=>fun h1 h2 h=>h1 h (h2 h)
  | _,.dn _,_=>fun h=>Classical.byContradiction h
  | _,.dn_intro _,_=>fun h hn=>hn h
  | _,.contra _ _ p,ρ=>fun hn hf=>hn (paProof_sound A P p ρ hf)
  | _,.mp p q,ρ=>paProof_sound A P p ρ (paProof_sound A P q ρ)
  | _,.refl _,_=>rfl
  | _,.eq_sub f s t,ρ=>by
    intro he hs
    have ht:teval A ρ s=teval A ρ t:=he
    apply (instAny_eval A f t ρ).mpr
    rw [←ht]
    exact (instAny_eval A f s ρ).mp hs
  | _,.peano f h,ρ=>P.1 f h ρ
  | _,.induction f,ρ=>inductionSentence_valid A P f ρ
  | _,.all_intro p,ρ=>fun x=>paProof_sound A P p (push x ρ)
  | _,.all_elim f t,ρ=>fun h=>(instAny_eval A f t ρ).mpr (h (teval A ρ t))
  | _,.all_distrib _ _,_=>fun h h₁ x=>h x (h₁ x)
  | _,.all_shift f g,ρ=>fun h hf x=>h x ((liftFormula_eval A f x ρ).mpr hf)
  | _,.ex_intro f t,ρ=>fun h=>⟨teval A ρ t,(instAny_eval A f t ρ).mp h⟩
  | _,.ex_dual f,ρ=>by
    classical
    intro h
    exact Classical.byContradiction (fun hn=>h (fun x hx=>hn ⟨x,hx⟩))
  | _,.ex_dual_rev _,_=>fun ⟨x,hx⟩ h=>h x hx

theorem universal_identity_in_full : Nonempty (PAProof (.all (.eq (.var 0) (.var 0)))):=
  ⟨.all_intro (.refl (.var 0))⟩

#print axioms instAny_eval
#print axioms inductionSentence_valid
#print axioms paProof_sound
#print axioms universal_identity_in_full
end ATG.PAResearch.L2669
