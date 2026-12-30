import ArenaHist2609
namespace ATG.PAResearch.R2609
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585 ATG.PAResearch.R2601
open Arithmetic (feval beta push)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0

-- Remove row zero dummy from a beta table by literal PA induction, not
-- external list indexing. Input k,a,c; witness p,q plus i and common value.
def shiftBetaD : DFormula :=
  .ex (.ex (dallBelow (.succ (.var 2))
    (.ex (dand (dbeta (.var 3) (.var 2) (.var 1) (.var 0))
               (dbeta (.var 5) (.var 6) (.succ (.var 1)) (.var 0))))))

def shiftBetaEnv (a c:A.α):A.Env
  | 0 => a| _ => c

theorem shiftBeta_eval (k a c:A.α):
    feval E (push k (shiftBetaEnv A a c)) shiftBetaD↔
      ∃p q,∀i,leP A i k→beta E p q i=beta E a c (A.succ i):=by
  unfold shiftBetaD
  change (∃p q,feval E _ (dallBelow _ _))↔_
  simp only [Arithmetic.dallBelow_eval E H]
  constructor
  · rintro ⟨p,q,h⟩
    refine ⟨p,q,?_⟩
    intro i hi
    obtain ⟨v,hv⟩:=h i ((lt_succ_le A C0 _ _).mpr hi)
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H] at hv
    exact hv.1.symm.trans hv.2
  · rintro ⟨p,q,h⟩
    refine ⟨p,q,?_⟩
    intro i hi
    refine ⟨beta E p q i,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H]
    exact ⟨rfl,h i ((lt_succ_le A C0 _ _).mp hi)⟩

theorem beta_shift_exists (k a c:A.α):
    ∃p q,∀i,leP A i k→beta E p q i=beta E a c (A.succ i):=by
  let ρ:=shiftBetaEnv A a c
  obtain ⟨p,q,h0⟩:=(B).singleton (beta E a c (A.succ A.zero))
  have hb:feval E (push A.zero ρ) shiftBetaD:=
    (shiftBeta_eval A P _ _ _).mpr ⟨p,q,fun i hi=>by
      have he:=le_antisymm A C0 _ _ hi (zero_le A C0 _)
      subst i
      exact h0⟩
  have hs(i:A.α)(hi:feval E (push i ρ) shiftBetaD):feval E (push (A.succ i) ρ) shiftBetaD:=by
    obtain ⟨p,q,hp⟩:=(shiftBeta_eval A P _ _ _).mp hi
    obtain ⟨r,s,hprev,hnew⟩:=(B).append p q i (beta E a c (A.succ (A.succ i)))
    apply (shiftBeta_eval A P _ _ _).mpr
    refine ⟨r,s,?_⟩
    intro j hj
    rcases (le_succ_cases A C0 _ _).mp hj with h|rfl
    · exact (hprev _ h).trans (hp j h)
    · exact hnew
  exact (shiftBeta_eval A P _ _ _).mp (I shiftBetaD ρ hb hs k)

theorem produced_arena_tables (T:RowHistory A)(w b u K:A.α)
    (hh:HistOK A P T w b u K)
    (hs:∀i,ltP A i K→ltP A (curs A P T i) (curs A P T (A.succ i))):
    ∃G:ArenaTables A,ParsedArenaRows A P G w b K T.ca T.cc∧ArenaOK A P G K:=by
  obtain ⟨oa,oc,ho⟩:=beta_shift_exists A P K T.oa T.oc
  obtain ⟨la,lc,hl⟩:=beta_shift_exists A P K T.la T.lc
  obtain ⟨ra,rc,hr⟩:=beta_shift_exists A P K T.ra T.rc
  obtain ⟨va,vc,hv⟩:=beta_shift_exists A P K T.va T.vc
  let G:ArenaTables A:=⟨oa,oc,la,lc,ra,rc,va,vc⟩
  have hp:ParsedArenaRows A P G w b K T.ca T.cc:=by
    intro i hi
    have hrow:RowStep A P w b i (curs A P T i) (curs A P T (A.succ i))
      (ops A P T (A.succ i)) (lhs A P T (A.succ i)) (rhs A P T (A.succ i)) (vars A P T (A.succ i)):=
        hh.2.2.2.2.2 i hi
    have hp: ArenaRow A P w b i (curs A P T i) (curs A P T (A.succ i))
      (ops A P T (A.succ i)) (lhs A P T (A.succ i)) (rhs A P T (A.succ i)) (vars A P T (A.succ i)):=
      (rowStep_success A P _ _ _ _ _ _ _ _ _ hrow).mpr (hs i hi)
    unfold opAt leftAt rightAt varAt
    change ArenaRow A P w b i (curs A P T i) (curs A P T (A.succ i))
      (beta E oa oc i) (beta E la lc i) (beta E ra rc i) (beta E va vc i)
    rw [ho _ (lt_le A _ _ hi),hl _ (lt_le A _ _ hi),hr _ (lt_le A _ _ hi),hv _ (lt_le A _ _ hi)]
    exact hp
  exact ⟨G,hp,parsed_arena_ok A P G w b K T.ca T.cc hp⟩

-- For every marked numeric body, construct a literal variable-arity row
-- history; if the resulting actual history succeeds, it produces the
-- required R2585 normalized arena tables with no separate descriptor axiom.
theorem actual_arena_decode (w b u K:A.α):
    ∃T:RowHistory A,HistOK A P T w b u K∧
      ((∀i,ltP A i K→ltP A (curs A P T i) (curs A P T (A.succ i)))→
        ∃G:ArenaTables A,ParsedArenaRows A P G w b K T.ca T.cc∧ArenaOK A P G K):=by
  obtain ⟨T,hT⟩:=history_total A P w b u K
  exact ⟨T,hT,fun hs=>produced_arena_tables A P T w b u K hT hs⟩

#print axioms shiftBeta_eval
#print axioms beta_shift_exists
#print axioms produced_arena_tables
#print axioms actual_arena_decode
end ATG.PAResearch.R2609
