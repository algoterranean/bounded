import Trace2717
namespace ATG.PAResearch.L2717
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701
open Arithmetic (feval teval push)
set_option maxHeartbeats 3500000

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

def shift (n j:A.α):A.α:=A.add (A.succ n) j

-- Env [m,n,a,b,d,e], bind r,s; first source is copied through n,
-- second source is copied for j<m. Copying counts, not last indices.
def copyFirstD:DFormula:=
  dallBelow (.succ (.var 3)) (.ex (dand
    (dbeta (.var 3) (.var 2) (.var 1) (.var 0))
    (dbeta (.var 6) (.var 7) (.var 1) (.var 0))))
def copySecondD:DFormula:=
  dallBelow (.var 2) (.ex (dand
    (dbeta (.var 3) (.var 2) (.add (.succ (.var 5)) (.var 1)) (.var 0))
    (dbeta (.var 8) (.var 9) (.var 1) (.var 0))))
def copyD:DFormula:=.ex (.ex (dand copyFirstD copySecondD))
def copyRel (n a b d e m r s:A.α):Prop:=
  (∀i,leP A i n→betaM A P r s i=betaM A P a b i)∧
  (∀j,ltP A j m→betaM A P r s (shift A n j)=betaM A P d e j)

theorem copyD_model (ρ:A.Env):
    feval A ρ copyD↔∃r s,copyRel A P (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 0) r s:=by
  change (∃r s,feval A (push s (push r ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,copyFirstD,copySecondD,pure_dall A P]
  change (∃r s,(∀i,ltP A i (A.succ (ρ 1))→∃y,feval A (push y (push i (push s (push r ρ)))) (dand _ _))∧
    (∀j,ltP A j (ρ 0)→∃y,feval A (push y (push j (push s (push r ρ)))) (dand _ _)))↔_
  simp only [Arithmetic.dand_eval,betaAt_model A P]
  change (∃r s,(∀i,ltP A i (A.succ (ρ 1))→∃y,y=betaM A P r s i∧y=betaM A P (ρ 2) (ρ 3) i)∧
    (∀j,ltP A j (ρ 0)→∃y,y=betaM A P r s (shift A (ρ 1) j)∧y=betaM A P (ρ 4) (ρ 5) j))↔_
  simp only [copyRel,lt_succ_le A C,exists_eq_left]

def copyEnv (n a b d e:A.α):A.Env
  | 0=>n | 1=>a | 2=>b | 3=>d | 4=>e | _=>A.zero

include P in
theorem copy_rel_exists (n a b d e m:A.α):∃r s,copyRel A P n a b d e m r s:=by
  let ρ:=copyEnv A n a b d e
  have hx (k:A.α):feval A (push k ρ) copyD↔∃r s,copyRel A P n a b d e k r s:=copyD_model A P _
  have hb:feval A (push A.zero ρ) copyD:=
    (hx _).mpr ⟨a,b,(fun _ _=>rfl),fun j hj=>False.elim (not_lt_zero A C j hj)⟩
  have hs (k:A.α) (hk:feval A (push k ρ) copyD):feval A (push (A.succ k) ρ) copyD:=by
    obtain ⟨r,s,hfirst,hsecond⟩:=(hx _).mp hk
    obtain ⟨r',s',hp,hn⟩:=(expanded_beta A C).append r s (A.add n k) (betaM A P d e k)
    apply (hx _).mpr
    refine ⟨r',s',?_,?_⟩
    · intro i hi
      have hh:leP A i (A.add n k):=le_trans A C _ _ _ hi (add_ge_left A n k)
      exact (hp i hh).trans (hfirst i hi)
    · intro j hj
      rcases (lt_succ_cases A C _ _).mp hj with hlt|rfl
      · have hle:leP A (shift A n j) (A.add n k):=by
          unfold shift
          rw [succ_add A C,←(C).addS]
          exact add_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hlt)
        exact (hp _ hle).trans (hsecond j hlt)
      · change betaM A P r' s' (A.succ (A.add n j))=betaM A P d e j at hn
        unfold shift
        rw [succ_add A C]
        exact hn
  exact (hx _).mp (P.2 copyD ρ hb hs m)

include P in
theorem shifted_index_decompose {n m k:A.α} (hk:leP A k (A.add n m)):
    leP A k n∨∃j,ltP A j m∧k=shift A n j:=by
  rcases le_total A C k n with h|h
  · exact Or.inl h
  · rcases (le_lt_or_eq A C _ _).mp h with hlt|he
    · obtain ⟨j,hj⟩:=hlt
      have he':k=shift A n j:=by
        unfold shift
        rw [succ_add A C,←(C).addS,hj]
      have hm:leP A (A.succ j) m:=by
        rw [←hj] at hk
        exact add_le_cancel_left A C _ _ _ hk
      exact Or.inr ⟨j,(succ_le_lt A C _ _).mp hm,he'⟩
    · exact Or.inl (by rw [he];exact le_refl A C _)

-- Local rule witnesses are invariant when an embedding preserves prior
-- lookups and strict earlier-index comparisons. No global PR program
-- identity is used on nonstandard data.
theorem local_transport {k a b k' r s y:A.α} (map:A.α→A.α)
    (hidx:∀i,ltP A i k→ltP A (map i) k')
    (hval:∀i,ltP A i k→betaM A P r s (map i)=betaM A P a b i)
    (h:LocalRel A P k a b y):LocalRel A P k' r s y:=by
  rcases h with h|h|h|h
  · exact Or.inl h
  · obtain ⟨i,j,f,hi,hj,he1,he2⟩:=h
    exact Or.inr (Or.inl ⟨map i,map j,f,hidx i hi,hidx j hj,(hval i hi).trans he1,(hval j hj).trans he2⟩)
  · obtain ⟨i,f,hi,he,hy⟩:=h
    exact Or.inr (Or.inr (Or.inl ⟨map i,f,hidx i hi,(hval i hi).trans he,hy⟩))
  · obtain ⟨i,f,g,hi,he,hy⟩:=h
    exact Or.inr (Or.inr (Or.inr ⟨map i,f,g,hidx i hi,(hval i hi).trans he,hy⟩))

include P in
theorem copy_trace (n a b q d e r s:A.α)
    (hf:TraceRel A P n a b) (hg:TraceRel A P q d e)
    (hcopy:copyRel A P n a b d e (A.succ q) r s):
    TraceRel A P (A.add n (A.succ q)) r s:=by
  intro k hk
  rcases shifted_index_decompose A P hk with h|⟨j,hj,rfl⟩
  · rw [hcopy.1 k h]
    exact local_transport A P id (fun _ hi=>hi)
      (fun i hi=>hcopy.1 i (le_trans A C _ _ _ (lt_le A _ _ hi) h)) (hf k h)
  · rw [hcopy.2 j hj]
    exact local_transport A P (shift A n)
      (fun i hi=>add_lt_mono_left A C _ _ _ hi)
      (fun i hi=>hcopy.2 i (lt_trans A C _ _ _ hi hj))
      (hg j ((lt_succ_le A C _ _).mp hj))

#print axioms copyD_model
#print axioms copy_rel_exists
#print axioms shifted_index_decompose
#print axioms local_transport
#print axioms copy_trace
end ATG.PAResearch.L2717
