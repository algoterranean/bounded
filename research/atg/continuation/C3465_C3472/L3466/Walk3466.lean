import GrammarComplete3458
import Adjacent3458
namespace ATG.PAResearch.L3466
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3458
open Arithmetic (feval beta push teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "B" => expanded_beta A C

-- [new,old,i,b,a,c,k,params...] -> [new,old,params...]
def walkEdgeMap3466:TS
  | 0 => .var 0
  | 1 => .var 1
  | j+2 => .var (j+7)
-- [x,b,a,c,k,params...] -> [x,c,params...]
def walkGoodMap3466:TS
  | 0 => .var 0
  | 1 => .var 3
  | j+2 => .var (j+5)
-- [x,b,a,c,k,params...] -> [x,params...]
def walkStopMap3466:TS
  | 0 => .var 0
  | j+1 => .var (j+5)

def walkEdges3466(f:DFormula):DFormula:=
  dallBelow (.var 2) (.ex (.ex
    (dand (dbeta (.var 4) (.var 3) (.var 2) (.var 1))
      (dand (dbeta (.var 4) (.var 3) (.succ (.var 2)) (.var 0))
        (substF walkEdgeMap3466 f)))))
def walkEnd3466(g stop:DFormula):DFormula:=
  .ex (dand (dbeta (.var 2) (.var 1) (.var 3) (.var 0))
    (dand (substF walkGoodMap3466 g)
      (dor (substF walkStopMap3466 stop) (.eq (.var 3) (.var 4)))))
def walkBody3466(f g stop:DFormula):DFormula:=
  dand (dle (.var 2) (.var 3))
    (dand (dbeta (.var 1) (.var 0) .zero .zero)
      (dand (walkEdges3466 f) (walkEnd3466 g stop)))
def walkD3466(f g stop:DFormula):DFormula:=.ex (.ex (.ex (walkBody3466 f g stop)))

def Walk3466(f g stop:DFormula)(ρ:A.Env)(k c a b:A.α):Prop:=
  leP A c k ∧ beta E a b A.zero=A.zero ∧
  (∀i,ltP A i c→feval E (push (beta E a b (A.succ i)) (push (beta E a b i) ρ)) f) ∧
  feval E (push (beta E a b c) (push c ρ)) g ∧
  (feval E (push (beta E a b c) ρ) stop ∨ c=k)

theorem walkEdgesExact3466(f:DFormula)(ρ:A.Env)(k c a b:A.α):
  feval E (push b (push a (push c (push k ρ)))) (walkEdges3466 f)↔
  ∀i,ltP A i c→feval E (push (beta E a b (A.succ i)) (push (beta E a b i) ρ)) f:=by
  rw [walkEdges3466,Arithmetic.dallBelow_eval E H]
  change (∀i,ltP A i c→∃u v,feval E (push v (push u (push i (push b (push a (push c (push k ρ))))))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.substF_eval]
  have hm(i u v:A.α):Arithmetic.envT E (push v (push u (push i (push b (push a (push c (push k ρ))))))) walkEdgeMap3466=push v (push u ρ):=by
    funext j;rcases j with _|_|j <;> rfl
  simp only [hm]
  constructor
  · intro h i hi
    obtain ⟨u,v,hu,hv,hf⟩:=h i hi
    exact hu ▸ hv ▸ hf
  · intro h i hi
    exact ⟨_,_,rfl,rfl,h i hi⟩

theorem walkEndExact3466(g stop:DFormula)(ρ:A.Env)(k c a b:A.α):
  feval E (push b (push a (push c (push k ρ)))) (walkEnd3466 g stop)↔
    feval E (push (beta E a b c) (push c ρ)) g ∧
    (feval E (push (beta E a b c) ρ) stop ∨ c=k):=by
  unfold walkEnd3466
  change (∃x,feval E (push x (push b (push a (push c (push k ρ))))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dor_eval,Arithmetic.substF_eval]
  have hg(x:A.α):Arithmetic.envT E (push x (push b (push a (push c (push k ρ))))) walkGoodMap3466=push x (push c ρ):=by
    funext j;rcases j with _|_|j <;> rfl
  have hs(x:A.α):Arithmetic.envT E (push x (push b (push a (push c (push k ρ))))) walkStopMap3466=push x ρ:=by
    funext j;cases j <;> rfl
  simp only [hg,hs]
  constructor
  · rintro ⟨x,hx,hh⟩
    change x=beta E a b c at hx
    change feval E (push x (push c ρ)) g ∧ (feval E (push x ρ) stop ∨ c=k) at hh
    exact hx ▸ hh
  · intro h;exact ⟨_,rfl,h⟩

theorem walkExact3466(f g stop:DFormula)(ρ:A.Env)(k:A.α):
  feval E (push k ρ) (walkD3466 f g stop)↔∃c a b,Walk3466 A P f g stop ρ k c a b:=by
  unfold walkD3466
  change (∃c a b,feval E (push b (push a (push c (push k ρ)))) (walkBody3466 f g stop))↔_
  simp only [walkBody3466,Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dbeta_eval E H,
    walkEdgesExact3466 A P,walkEndExact3466 A P,Walk3466]
  constructor
  · rintro ⟨c,a,b,h1,h2,h3,h4⟩
    exact ⟨c,a,b,h1,h2.symm,h3,h4⟩
  · rintro ⟨c,a,b,h1,h2,h3,h4⟩
    exact ⟨c,a,b,h1,h2.symm,h3,h4⟩

-- A genuinely literal PA finite walk; stopping preserves a prefix, otherwise
-- append one represented beta entry, and retain the actual state predicate.
include P in
theorem walkExists3466(f g stop:DFormula)(ρ:A.Env)
  (base:feval E (push A.zero (push A.zero ρ)) g)
  (step:∀c x,feval E (push x (push c ρ)) g→
    ¬feval E (push x ρ) stop→∃y,feval E (push y (push x ρ)) f∧feval E (push y (push (A.succ c) ρ)) g)
  (k:A.α):∃c a b,Walk3466 A P f g stop ρ k c a b:=by
  have hb:feval E (push A.zero ρ) (walkD3466 f g stop):=by
    obtain ⟨a,b,h0⟩:=(B).singleton A.zero
    apply (walkExact3466 A P f g stop ρ _).mpr
    refine ⟨A.zero,a,b,le_refl A C _,h0,fun i hi=>False.elim (not_lt_zero A C i hi),?_,Or.inr rfl⟩
    change beta E a b A.zero=A.zero at h0
    rw [h0];exact base
  have hs(k:A.α)(hk:feval E (push k ρ) (walkD3466 f g stop)):
      feval E (push (A.succ k) ρ) (walkD3466 f g stop):=by
    obtain ⟨c,a,b,hc,h0,he,hg,hStop⟩:=(walkExact3466 A P f g stop ρ k).mp hk
    apply (walkExact3466 A P f g stop ρ _).mpr
    by_cases h:feval E (push (beta E a b c) ρ) stop
    · exact ⟨c,a,b,le_trans A C _ _ _ hc (lt_le A _ _ (lt_self_succ A C _)),h0,he,hg,Or.inl h⟩
    · have hEq:=hStop.resolve_left h
      subst c
      obtain ⟨y,hy,hgy⟩:=step k (beta E a b k) hg h
      obtain ⟨r,s,hprev,hnew⟩:=(B).append a b k y
      refine ⟨A.succ k,r,s,le_refl A C _,(hprev _ (zero_le A C _)).trans h0,?_,hnew ▸ hgy,Or.inr rfl⟩
      intro i hi
      rcases (lt_succ_cases A C _ _).mp hi with hlt|rfl
      · rw [hprev _ ((succ_le_lt A C _ _).mpr hlt),hprev _ (lt_le A _ _ hlt)]
        exact he i hlt
      · change beta E r s (A.succ i)=y at hnew
        rw [hnew,hprev _ (le_refl A C _)];exact hy
  exact (walkExact3466 A P f g stop ρ k).mp (expanded_induction A C (walkD3466 f g stop) ρ hb hs k)

#print axioms walkEdgesExact3466
#print axioms walkEndExact3466
#print axioms walkExact3466
#print axioms walkExists3466
end ATG.PAResearch.L3466
