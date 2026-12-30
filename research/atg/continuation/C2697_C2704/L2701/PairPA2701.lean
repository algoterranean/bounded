import PRGraphBase2693
namespace ATG.PAResearch.L2701
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2693
open Arithmetic (feval teval push)
set_option maxHeartbeats 2500000

variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def sq (A:Arithmetic) (x:A.α):A.α:=A.mul x x
def Shell (A:Arithmetic) (q n:A.α):Prop:=
  leP A (sq A q) n ∧ ltP A n (sq A (A.succ q))

include P in
theorem sq_succ (x:A.α):sq A (A.succ x)=A.succ (A.add (sq A x) (A.add x x)):=by
  unfold sq
  rw [(C).mulS,succ_mul A C,(C).addS,add_assoc A C]

include P in
theorem sq_strict {x y:A.α} (h:ltP A x y):ltP A (sq A x) (sq A y):=by
  have hy:ltP A A.zero y:=le_lt_trans A C _ _ _ (zero_le A C x) h
  have h1:=mul_mono_left A C x y x (lt_le A _ _ h)
  have h2:=mul_lt_mono_left A C x y y hy h
  rw [mul_comm A C y x] at h2
  exact le_lt_trans A C _ _ _ h1 h2

include P in
theorem sq_mono {x y:A.α} (h:leP A x y):leP A (sq A x) (sq A y):=by
  rcases (le_lt_or_eq A C x y).mp h with hx|rfl
  · exact lt_le A _ _ (sq_strict A P hx)
  · exact le_refl A C _

def squareFloorD:DFormula:=
  .ex (dand (dle (.mul (.var 0) (.var 0)) (.var 1))
    (dlt (.var 1) (.mul (.succ (.var 0)) (.succ (.var 0)))))
theorem squareFloorD_exact (ρ:A.Env):
    feval A ρ squareFloorD↔∃q,Shell A q (ρ 0):=by
  change (∃q,feval A (push q ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,dle_eval_pure,dlt_eval_pure]
  rfl

include P in
theorem square_floor_exists (n:A.α):∃q,Shell A q n:=by
  let ρ:A.Env:=fun _=>A.zero
  have hx (n:A.α):feval A (push n ρ) squareFloorD↔∃q,Shell A q n:=squareFloorD_exact A _
  have h0:feval A (push A.zero ρ) squareFloorD:=by
    apply (hx _).mpr
    refine ⟨A.zero,?_,?_⟩
    · unfold sq;rw [(C).mul0];exact le_refl A C _
    · have h:=sq_strict A P (succ_pos A C A.zero)
      unfold sq at h
      rw [(C).mul0] at h
      exact h
  have hs (n:A.α) (hn:feval A (push n ρ) squareFloorD):
      feval A (push (A.succ n) ρ) squareFloorD:=by
    obtain ⟨q,hq0,hq1⟩:=(hx _).mp hn
    apply (hx _).mpr
    have hnq:leP A (A.succ n) (sq A (A.succ q)):=(succ_le_lt A C _ _).mpr hq1
    rcases (le_lt_or_eq A C _ _).mp hnq with hh|hh
    · exact ⟨q,le_trans A C _ _ _ hq0 (lt_le A _ _ (lt_self_succ A C n)),hh⟩
    · refine ⟨A.succ q,(by rw [hh];exact le_refl A C _),?_⟩
      rw [hh]
      exact sq_strict A P (lt_self_succ A C _)
  exact (hx _).mp (P.2 squareFloorD ρ h0 hs n)

include P in
theorem square_floor_unique {n q r:A.α} (hq:Shell A q n) (hr:Shell A r n):q=r:=by
  rcases trichotomy A C q r with h|h|h
  · have hh:=sq_mono A P ((succ_le_lt A C _ _).mpr h)
    have hbad:=le_trans A C _ _ _ hh hr.1
    exact False.elim (lt_not_le A C _ _ hq.2 hbad)
  · exact h
  · have hh:=sq_mono A P ((succ_le_lt A C _ _).mpr h)
    have hbad:=le_trans A C _ _ _ hh hq.1
    exact False.elim (lt_not_le A C _ _ hr.2 hbad)

def PairRel (A:Arithmetic) (a b n:A.α):Prop:=
  (ltP A a b ∧ n=A.add (sq A b) a)∨
  (¬ltP A a b ∧ n=A.add (A.add (sq A a) a) b)

theorem pairAt_model (ρ:A.Env) (a b n:PATerm):
    feval A ρ (pairAt a b n)↔PairRel A (teval A ρ a) (teval A ρ b) (teval A ρ n):=by
  rw [pairAt,Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,dlt_eval_pure]
  change ((ltP A _ _ ∧ _)∨((¬feval A ρ (dlt a b))∧_))↔_
  rw [dlt_eval_pure]
  rfl

theorem pair_total_fun (a b:A.α):∃n,PairRel A a b n ∧ ∀n',PairRel A a b n'→n'=n:=by
  classical
  by_cases h:ltP A a b
  · refine ⟨_,Or.inl ⟨h,rfl⟩,?_⟩
    rintro n' (h'|h')
    · exact h'.2
    · exact False.elim (h'.1 h)
  · refine ⟨_,Or.inr ⟨h,rfl⟩,?_⟩
    rintro n' (h'|h')
    · exact False.elim (h h'.1)
    · exact h'.2

-- Residual uniquely identifies a point of the square shell: the lower
-- arm has residual <q, the upper arm has residual q+b.
def ShellRep (A:Arithmetic) (a b n q r:A.α):Prop:=
  Shell A q n ∧ n=A.add (sq A q) r ∧
  ((ltP A r q ∧ a=r ∧ b=q)∨(¬ltP A r q ∧ a=q ∧ r=A.add q b))

include P in
theorem shell_of_residual {q r n:A.α} (hn:n=A.add (sq A q) r)
    (hr:leP A r (A.add q q)):Shell A q n:=by
  constructor
  · rw [hn];exact add_ge_left A _ _
  · rw [hn,sq_succ A P,←(C).addS]
    exact add_lt_mono_left A C _ _ _ ((lt_succ_le A C _ _).mpr hr)

include P in
theorem pair_shellrep {a b n:A.α} (h:PairRel A a b n):∃q r,ShellRep A a b n q r:=by
  rcases h with ⟨h,he⟩|⟨h,he⟩
  · have hr:leP A a (A.add b b):=le_trans A C _ _ _ (lt_le A _ _ h) (add_ge_left A _ _)
    exact ⟨b,a,shell_of_residual A P he hr,he,Or.inl ⟨h,rfl,rfl⟩⟩
  · have hb:=not_lt_le A C _ _ h
    have hr:leP A (A.add a b) (A.add a a):=add_mono_left A C _ _ _ hb
    have he':n=A.add (sq A a) (A.add a b):=by rw [←add_assoc A C];exact he
    have hnlt:¬ltP A (A.add a b) a:=fun hh=>lt_not_le A C _ _ hh (add_ge_left A _ _)
    exact ⟨a,A.add a b,shell_of_residual A P he' hr,he',Or.inr ⟨hnlt,rfl,rfl⟩⟩

include P in
theorem unpair_exists (n:A.α):∃a b,PairRel A a b n:=by
  obtain ⟨q,hq⟩:=square_floor_exists A P n
  obtain ⟨r,hr⟩:=hq.1
  by_cases h:ltP A r q
  · exact ⟨r,q,Or.inl ⟨h,hr.symm⟩⟩
  · obtain ⟨b,hb⟩:=not_lt_le A C _ _ h
    have hbound:ltP A r (A.succ (A.add q q)):=by
      have hh:=hq.2
      rw [←hr,sq_succ A P,←(C).addS] at hh
      exact add_lt_cancel_left A C _ _ _ hh
    have hble:leP A b q:=by
      have hp:leP A r (A.add q q):=(lt_succ_le A C _ _).mp hbound
      rw [←hb] at hp
      exact add_le_cancel_left A C _ _ _ hp
    have hnlt:¬ltP A q b:=fun hh=>lt_not_le A C _ _ hh hble
    refine ⟨q,b,Or.inr ⟨hnlt,?_⟩⟩
    rw [←hr,←hb,add_assoc A C]

include P in
theorem unpair_unique {a b a' b' n:A.α}
    (h:PairRel A a b n) (h':PairRel A a' b' n):a=a' ∧ b=b':=by
  obtain ⟨q,r,hq,hr,hcase⟩:=pair_shellrep A P h
  obtain ⟨q',r',hq',hr',hcase'⟩:=pair_shellrep A P h'
  have hqq:=square_floor_unique A P hq hq'
  subst q'
  have hrr:r=r':=add_cancel_left A C _ _ _ (hr.symm.trans hr')
  subst r'
  rcases hcase with h|h <;> rcases hcase' with h'|h'
  · exact ⟨h.2.1.trans h'.2.1.symm,h.2.2.trans h'.2.2.symm⟩
  · exact False.elim (h'.1 h.1)
  · exact False.elim (h.1 h'.1)
  · exact ⟨h.2.1.trans h'.2.1.symm,add_cancel_left A C _ _ _ (h.2.2.symm.trans h'.2.2)⟩

#print axioms square_floor_exists
#print axioms square_floor_unique
#print axioms pairAt_model
#print axioms pair_total_fun
#print axioms unpair_exists
#print axioms unpair_unique
end ATG.PAResearch.L2701
