import GraphModelBase2701
namespace ATG.PAResearch.L2701
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2621
open ATG.PAResearch.L2693
open Arithmetic (feval teval push beta)
set_option maxHeartbeats 4000000

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

noncomputable def betaM (A:Arithmetic.{0})(P:ModelsPA A)(a c i:A.α):A.α:=beta (expanded A (core_of_literal_PA A P)) a c i

theorem betaAt_model (ρ:A.Env) (a c i x:PATerm):
    feval A ρ (dbeta a c i x)↔teval A ρ x=betaM A P (teval A ρ a) (teval A ρ c) (teval A ρ i):=by
  rw [←feval_expanded A C,Arithmetic.dbeta_eval E H]
  simp only [teval_expanded,betaM]

theorem baseD_model {f:Nat→Nat} {F:StandardGraph f} {h:A.α→A.α}
    (hf:∀ρ:A.Env,feval A ρ F.form↔ρ 1=h (ρ 0)) (ρ:A.Env):
    feval A ρ (baseD F)↔betaM A P (ρ 1) (ρ 0) A.zero=h (ρ 2):=by
  change (∃ v,feval A (push v ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,graphAt_model A hf]
  change (∃v,v=betaM A P (ρ 1) (ρ 0) A.zero∧v=h (ρ 2))↔_
  constructor
  · rintro ⟨v,rfl,hv⟩;exact hv
  · intro hv;exact ⟨_,rfl,hv⟩

theorem stepD_model {g:Nat→Nat} {G:StandardGraph g} {h:A.α→A.α}
    (hg:∀ρ:A.Env,feval A ρ G.form↔ρ 1=h (ρ 0)) (ρ:A.Env):
    feval A ρ (stepD G)↔betaM A P (ρ 2) (ρ 1) (A.succ (ρ 0))=
      h (pairVal A (ρ 3) (pairVal A (ρ 0) (betaM A P (ρ 2) (ρ 1) (ρ 0)))):=by
  change (∃u v r s,feval A (push s (push r (push v (push u ρ)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P,pairAt_model_value,graphAt_model A hg]
  change (∃u v r s,u=betaM A P (ρ 2) (ρ 1) (ρ 0)∧v=betaM A P (ρ 2) (ρ 1) (A.succ (ρ 0))∧
    r=pairVal A (ρ 0) u∧s=pairVal A (ρ 3) r∧v=h s)↔_
  constructor
  · rintro ⟨u,v,r,s,rfl,rfl,rfl,rfl,hv⟩;exact hv
  · intro hv;exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,hv⟩

def RecSeq (A:Arithmetic.{0})(P:ModelsPA A)(f g:A.α→A.α)(z n a c:A.α):Prop:=
  betaM A P a c A.zero=f z ∧
  ∀i,ltP A i n→betaM A P a c (A.succ i)=g (pairVal A z (pairVal A i (betaM A P a c i)))

def RecRel (A:Arithmetic.{0})(P:ModelsPA A)(f g:A.α→A.α)(z n y:A.α):Prop:=
  ∃a c,RecSeq A P f g z n a c ∧ y=betaM A P a c n

theorem recD_model {f g:Nat→Nat} {F:StandardGraph f} {G:StandardGraph g} {f' g':A.α→A.α}
    (hf:∀ρ:A.Env,feval A ρ F.form↔ρ 1=f' (ρ 0)) (hg:∀ρ:A.Env,feval A ρ G.form↔ρ 1=g' (ρ 0))
    (ρ:A.Env):feval A ρ (recD F G)↔RecRel A P f' g' (ρ 0) (ρ 1) (ρ 2):=by
  unfold RecRel RecSeq
  change (∃a c,feval A (push c (push a ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,baseD_model A P hf,pure_dall A P,stepD_model A P hg,betaAt_model A P,Arithmetic.teval,Arithmetic.push,and_assoc]

theorem recAt_model {f g:Nat→Nat} {F:StandardGraph f} {G:StandardGraph g} {f' g':A.α→A.α}
    (hf:∀ρ:A.Env,feval A ρ F.form↔ρ 1=f' (ρ 0)) (hg:∀ρ:A.Env,feval A ρ G.form↔ρ 1=g' (ρ 0))
    (z n y:PATerm) (ρ:A.Env):
    feval A ρ (recAt F G z n y)↔RecRel A P f' g' (teval A ρ z) (teval A ρ n) (teval A ρ y):=by
  rw [recAt,Arithmetic.substF_eval,recD_model A P hf hg]
  rfl

-- Actual literal induction over the arbitrary-carrier recursion sequence.
-- Environment [n,z,...]; bind y and run recAt on [y,n,z,...].
def recTotalD {f g:Nat→Nat} (F:StandardGraph f) (G:StandardGraph g):DFormula:=
  .ex (recAt F G (.var 2) (.var 1) (.var 0))

theorem recTotalD_model {f g:Nat→Nat} {F:StandardGraph f} {G:StandardGraph g} {f' g':A.α→A.α}
    (hf:∀ρ:A.Env,feval A ρ F.form↔ρ 1=f' (ρ 0)) (hg:∀ρ:A.Env,feval A ρ G.form↔ρ 1=g' (ρ 0))
    (ρ:A.Env):feval A ρ (recTotalD F G)↔∃a c,RecSeq A P f' g' (ρ 1) (ρ 0) a c:=by
  change (∃y,feval A (push y ρ) (recAt F G (.var 2) (.var 1) (.var 0)))↔_
  simp only [recAt_model A P hf hg]
  change (∃y,RecRel A P f' g' (ρ 1) (ρ 0) y)↔_
  constructor
  · rintro ⟨y,a,c,h,_⟩;exact ⟨a,c,h⟩
  · rintro ⟨a,c,h⟩;exact ⟨_,a,c,h,rfl⟩

theorem rec_seq_exists {f g:Nat→Nat} {F:StandardGraph f} {G:StandardGraph g} {f' g':A.α→A.α}
    (hf:∀ρ:A.Env,feval A ρ F.form↔ρ 1=f' (ρ 0)) (hg:∀ρ:A.Env,feval A ρ G.form↔ρ 1=g' (ρ 0))
    (z n:A.α):∃a c,RecSeq A P f' g' z n a c:=by
  let ρ:A.Env:=fun _=>z
  have hx (n:A.α):feval A (push n ρ) (recTotalD F G)↔∃a c,RecSeq A P f' g' z n a c:=
    recTotalD_model A P hf hg _
  have hb:feval A (push A.zero ρ) (recTotalD F G):=by
    obtain ⟨a,c,h⟩:=(expanded_beta A C).singleton (f' z)
    apply (hx _).mpr
    exact ⟨a,c,h,fun i hi=>False.elim (not_lt_zero A C i hi)⟩
  have hs (n:A.α) (hn:feval A (push n ρ) (recTotalD F G)):
      feval A (push (A.succ n) ρ) (recTotalD F G):=by
    obtain ⟨a,c,h0,hstep⟩:=(hx _).mp hn
    obtain ⟨r,s,hp,hn⟩:=(expanded_beta A C).append a c n (g' (pairVal A z (pairVal A n (betaM A P a c n))))
    apply (hx _).mpr
    refine ⟨r,s,(hp _ (zero_le A C _)).trans h0,?_⟩
    intro i hi
    rcases (lt_succ_cases A C _ _).mp hi with hlt|rfl
    · change betaM A P r s (A.succ i)=g' (pairVal A z (pairVal A i (betaM A P r s i)))
      rw [show betaM A P r s (A.succ i)=betaM A P a c (A.succ i) from hp _ ((succ_le_lt A C _ _).mpr hlt),
        show betaM A P r s i=betaM A P a c i from hp _ (lt_le A _ _ hlt)]
      exact hstep _ hlt
    · change betaM A P r s (A.succ i)=g' (pairVal A z (pairVal A i (betaM A P a c i))) at hn
      rw [hn,show betaM A P r s i=betaM A P a c i from hp _ (le_refl A C _)]
  exact (hx _).mp (P.2 (recTotalD F G) ρ hb hs n)

theorem rec_seq_unique (f g:A.α→A.α) {z n a c r s:A.α}
    (h:RecSeq A P f g z n a c) (h':RecSeq A P f g z n r s):
    betaM A P a c n=betaM A P r s n:=
  histories_unique E H (expanded_induction A C) n a c r s
    (fun i u=>g (pairVal A z (pairVal A i u))) (h.1.trans h'.1.symm) h.2 h'.2 n (le_refl A C _)

theorem rec_rel_total_unique {f g:Nat→Nat} {F:StandardGraph f} {G:StandardGraph g} {f' g':A.α→A.α}
    (hf:∀ρ:A.Env,feval A ρ F.form↔ρ 1=f' (ρ 0)) (hg:∀ρ:A.Env,feval A ρ G.form↔ρ 1=g' (ρ 0))
    (z n:A.α):∃y,RecRel A P f' g' z n y ∧ ∀y',RecRel A P f' g' z n y'→y'=y:=by
  obtain ⟨a,c,h⟩:=rec_seq_exists A P hf hg z n
  refine ⟨_,⟨a,c,h,rfl⟩,?_⟩
  rintro y' ⟨r,s,h',rfl⟩
  exact rec_seq_unique A P f' g' h' h

#print axioms recD_model
#print axioms recTotalD_model
#print axioms rec_seq_exists
#print axioms rec_seq_unique
#print axioms rec_rel_total_unique
end ATG.PAResearch.L2701
