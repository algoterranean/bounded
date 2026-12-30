import NativeChecks2573
import Fold2593
set_option linter.unusedSimpArgs false
namespace ATG.PAResearch.R2593
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2573 ATG.PAResearch.R2585
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.PrefixVerifier PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "M" => actual_PA_words A P

-- These are exact historical recognizers, not a new raw-parser grammar.
def clauseEnv (N start len:A.α):NEnv M
  | 0=>N | 1=>start | 2=>len | _=>A.zero
def literalEnv (N start len i name sign:A.α):NEnv M
  | 0=>N | 1=>start | 2=>len | 3=>i | 4=>name | 5=>sign | _=>A.zero

def ClauseRecognized (z w N start len:A.α):Prop :=
  Eval M (clauseEnv A P N start len) (rawInputs M z w) clauseFormula

def LiteralRecognized (z w N start len i name sign:A.α):Prop :=
  Eval M (literalEnv A P N start len i name sign) (rawInputs M z w) rawLiteralFormula

theorem everyClause_extract (z w N:A.α)
    (h:Eval M (fun j=>if j=0 then N else A.zero) (rawInputs M z w) everyClauseSatFormula):
    ∀start len,leP A start N→leP A len N→ClauseRecognized A P z w N start len→
      ∃i name sign,leP A i N∧leP A name N∧leP A sign (oneA A)∧
        LiteralRecognized A P z w N start len i name sign∧
          ((M).bit name w↔sign=oneA A):=by
  simp only [everyClauseSatFormula,eval_allP,eval_impP,eval_ex,eval_conj,eval_iffP,eval_bitE,eval_eqE,
    clauseP,rawLiteralP,eval_appP,mval_one,shift_stable (stable_free _ _),
    stable_vals_2 (stable_free _ _),stable_vals_3 (stable_free _ _),stable_vals_4 (stable_free _ _),
    stable_vals_5 (stable_free _ _),shift_stable (stable_boundVar _),stable_vals_2 (stable_boundVar _),
    stable_vals_3 (stable_boundVar _),stable_vals_4 (stable_boundVar _),
    val_boundVar,val_free,Nat.zero_add] at h
  intro start len hs hl hc
  have hcl : (fun j=>evalTerm M
      (ATG.TwoSorted.push len (ATG.TwoSorted.push start (fun j=>if j=0 then N else A.zero))) (rawInputs M z w)
      (([free 0,boundVar 0,boundVar 1].map (fun u=>u 2))[j]?.getD NTerm.zero)) =
      clauseEnv A P N start len := by
    funext j;rcases j with _|_|_|j <;> rfl
  have hlit (i name sign:A.α) : (fun j=>evalTerm M
      (ATG.TwoSorted.push sign (ATG.TwoSorted.push name (ATG.TwoSorted.push i
        (ATG.TwoSorted.push len (ATG.TwoSorted.push start (fun j=>if j=0 then N else A.zero)))))) (rawInputs M z w)
      (([free 0,boundVar 0,boundVar 1,boundVar 2,boundVar 3,boundVar 4].map (fun u=>u 5))[j]?.getD NTerm.zero)) =
      literalEnv A P N start len i name sign := by
    funext j;rcases j with _|_|_|_|_|_|j <;> rfl
  have hh:=h start hs len hl
  rw [hcl] at hh
  obtain ⟨i,hi,name,hn,sg,hsg,hr,hb⟩:=hh hc
  rw [hlit] at hr
  exact ⟨i,name,sg,hi,hn,hsg,hr,hb⟩

#print axioms everyClause_extract

theorem accepted_raw_nonempty (z w:A.α)
    (hne:(M).length z≠oneA A)
    (hv:Check A P rawCheckD (rawEnv A z w)) :
    ∃ N cap, (M).length z=suc M ((M).mul (nv M 3) N) ∧
      Eval M (fun j=>if j=0 then N else A.zero) (rawInputs M z w) everyClauseSatFormula ∧
      Eval M (fun j=>if j=0 then N else if j=1 then cap else A.zero) (rawInputs M z w) widthFormula := by
  have h:Eval M (fun _=>A.zero) (rawInputs M z w) actualRawVerifierFormula:=
    (ordinary_eval_nonempty M z w hne _).mp ((rawCheck_exact A P z w).mp hv)
  simp only [actualRawVerifierFormula,eval_ex,eval_appP,mval_lenI] at h
  obtain ⟨N,_,h⟩:=h
  have he : (fun i=>evalTerm M (ATG.TwoSorted.push N (fun _=>A.zero)) (rawInputs M z w)
      (([boundVar 0].map (fun a=>a 1))[i]?.getD NTerm.zero)) =
       (fun i=>if i=0 then N else A.zero) := by
    funext i;cases i <;> rfl
  rw [he] at h
  simp only [globalVerifierNFormula,eval_conj,eval_eqE,eval_bitE,eval_ex,eval_appP,
    grammarP,widthP,maxWitnessP,everyClauseSatP,
    mval_times,mval_N,mval_succ,mval_lenI,shift_stable (stable_free _ _),val_boundVar,val_free,Nat.zero_add] at h
  obtain ⟨hlen,hmark,hgrammar,cap,hcap,hwlen,hwmark,hwidth,hmax,hclauses⟩:=h
  have hC : (fun i=>evalTerm M (ATG.TwoSorted.push cap (fun i=>if i=0 then N else A.zero))
        (rawInputs M z w) (([free 0].map (fun a=>a 1))[i]?.getD NTerm.zero)) =
        (fun j=>if j=0 then N else A.zero) := by
    funext j;cases j <;> rfl
  have hW : (fun i=>evalTerm M (ATG.TwoSorted.push cap (fun i=>if i=0 then N else A.zero))
        (rawInputs M z w) (([free 0,boundVar 0].map (fun a=>a 1))[i]?.getD NTerm.zero)) =
        (fun j=>if j=0 then N else if j=1 then cap else A.zero) := by
    funext j;rcases j with _|_|j <;> rfl
  rw [hC] at hclauses
  rw [hW] at hwidth
  refine ⟨N,cap,?_,hclauses,hwidth⟩
  simp only [if_true] at hlen
  exact hlen

#print axioms accepted_raw_nonempty

theorem nv_actual (k:Nat):nv M k=numA A k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change A.add (nv M k) (oneA A)=A.succ (numA A k)
    rw [ih,add_one A C0]

theorem raw_count_unique (z N N':A.α)
    (h: (M).length z=suc M ((M).mul (nv M 3) N))
    (h':(M).length z=suc M ((M).mul (nv M 3) N')):N=N':=by
  have he:=h.symm.trans h'
  rw [actual_suc A P,actual_suc A P,nv_actual A P] at he
  have he':A.mul (numA A 3) N=A.mul (numA A 3) N':=(C0).inj _ _ he
  have h3:ltP A A.zero (numA A 3):=succ_pos A C0 (numA A 2)
  rcases trichotomy A C0 N N' with hlt|heq|hgt
  · have hh:=mul_lt_mono_left A C0 N N' (numA A 3) h3 hlt
    rw [he'] at hh
    exact False.elim (lt_irrefl A C0 _ hh)
  · exact heq
  · have hh:=mul_lt_mono_left A C0 N' N (numA A 3) h3 hgt
    rw [he'] at hh
    exact False.elim (lt_irrefl A C0 _ hh)

theorem accepted_exact_raw_clauses (z w N:A.α)
    (hne:(M).length z≠oneA A)
    (hN:(M).length z=suc M ((M).mul (nv M 3) N))
    (hv:Check A P rawCheckD (rawEnv A z w)) :
    ∀start len,leP A start N→leP A len N→ClauseRecognized A P z w N start len→
      ∃i name sign,leP A i N∧leP A name N∧leP A sign (oneA A)∧
        LiteralRecognized A P z w N start len i name sign∧
        ((M).bit name w↔sign=oneA A):=by
  obtain ⟨N',cap,hN',hclauses,_⟩:=accepted_raw_nonempty A P z w hne hv
  have he:=raw_count_unique A P z N N' hN hN'
  subst N'
  exact everyClause_extract A P z w N hclauses

#print axioms raw_count_unique
#print axioms accepted_exact_raw_clauses
end ATG.PAResearch.R2593
