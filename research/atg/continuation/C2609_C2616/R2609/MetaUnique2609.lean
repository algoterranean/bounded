import Meta2609
import RowUnique2609
namespace ATG.PAResearch.R2609
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2577 ATG.PAResearch.R2585 ATG.PAResearch.R2601
open Arithmetic (feval beta push)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "I" => expanded_induction A C0

include P in
theorem metaRule_unique (op v ln ls rs lm rm z m z' m':A.α)
    (h:MetaRule A op v ln ls rs lm rm z m)(h':MetaRule A op v ln ls rs lm rm z' m'):
    z=z'∧m=m':=by
  rcases h with ⟨ho,hz,hm⟩|⟨ho,hz,hm⟩|⟨ho,hz,hm⟩|⟨ho,hz,hm⟩ <;>
    rcases h' with ⟨ho',hz',hm'⟩|⟨ho',hz',hm'⟩|⟨ho',hz',hm'⟩|⟨ho',hz',hm'⟩
  all_goals try exact ⟨hz.trans hz'.symm,hm.trans hm'.symm⟩
  all_goals try exact ⟨hz.trans hz'.symm,maxRel_unique A P _ _ _ _ hm hm'⟩
  all_goals try
    first
    | rcases ho with h|h <;> rcases ho' with h'|h'|h'|h' <;>
      have hh:=(num_tag_eq A P _ _).mp (h.symm.trans h') <;> omega
    | rcases ho with h|h|h|h <;> rcases ho' with h'|h' <;>
      have hh:=(num_tag_eq A P _ _).mp (h.symm.trans h') <;> omega
    | rcases ho with h|h|h|h <;> have hh:=(num_tag_eq A P _ _).mp (h.symm.trans ho') <;> omega
    | rcases ho' with h|h|h|h <;> have hh:=(num_tag_eq A P _ _).mp (ho.symm.trans h) <;> omega
    | rcases ho with h|h <;> have hh:=(num_tag_eq A P _ _).mp (h.symm.trans ho') <;> omega
    | rcases ho' with h|h <;> have hh:=(num_tag_eq A P _ _).mp (ho.symm.trans h) <;> omega
    | have hh:=(num_tag_eq A P _ _).mp (ho.symm.trans ho'); omega

-- Pair of literal equality-prefix formulas. Free k,a,c,r,s,a',c',r',s',K.
def szMap : TS
  | 0=>.var 0 | 1=>.zero | 2=>.var 1 | 3=>.var 2 | 4=>.var 5 | 5=>.var 6 | _=>.var 9
def mvMap : TS
  | 0=>.var 0 | 1=>.zero | 2=>.var 3 | 3=>.var 4 | 4=>.var 7 | 5=>.var 8 | _=>.var 9

def metaEqD : DFormula := dand (substF szMap eqValPrefixD) (substF mvMap eqValPrefixD)

def metaEqEnv (a c r s a' c' r' s' K:A.α):A.Env
  | 0=>a | 1=>c | 2=>r | 3=>s | 4=>a' | 5=>c' | 6=>r' | 7=>s' | _=>K

theorem metaEq_eval (k a c r s a' c' r' s' K:A.α):
    feval E (push k (metaEqEnv A a c r s a' c' r' s' K)) metaEqD↔
    ((leP A k K→∀j,leP A j k→beta E a c j=beta E a' c' j)∧
    (leP A k K→∀j,leP A j k→beta E r s j=beta E r' s' j)):=by
  unfold metaEqD
  rw [Arithmetic.dand_eval,Arithmetic.substF_eval,Arithmetic.substF_eval]
  have hm:Arithmetic.envT E (push k (metaEqEnv A a c r s a' c' r' s' K)) szMap=
    push k (eqEnv A A.zero a c a' c' K):=by
    funext j;rcases j with _|_|_|_|_|_|j <;> rfl
  have hn:Arithmetic.envT E (push k (metaEqEnv A a c r s a' c' r' s' K)) mvMap=
    push k (eqEnv A A.zero r s r' s' K):=by
    funext j;rcases j with _|_|_|_|_|_|j <;> rfl
  rw [hm,hn]
  have h1:=eqValPrefix_eval A P A.zero a c a' c' K k
  have h2:=eqValPrefix_eval A P A.zero r s r' s' K k
  rw [zero_add A C0] at h1 h2
  exact ⟨fun h=>⟨h1.mp h.1,h2.mp h.2⟩,fun h=>⟨h1.mpr h.1,h2.mpr h.2⟩⟩

theorem metadata_unique (G:ArenaTables A)(K a c r s a' c' r' s':A.α)
    (hg:ArenaOK A P G K)(h:MetaHist A P G K a c r s)(h':MetaHist A P G K a' c' r' s'):
    ∀j,leP A j K→beta E a c j=beta E a' c' j∧beta E r s j=beta E r' s' j:=by
  let ρ:=metaEqEnv A a c r s a' c' r' s' K
  have hb:feval E (push A.zero ρ) metaEqD:=
    (metaEq_eval A P _ _ _ _ _ _ _ _ _ _).mpr
      ⟨fun _ j hj=>by
        have he:=le_antisymm A C0 _ _ hj (zero_le A C0 _)
        subst j;exact h.1.trans h'.1.symm,
       fun _ j hj=>by
        have he:=le_antisymm A C0 _ _ hj (zero_le A C0 _)
        subst j;exact h.2.1.trans h'.2.1.symm⟩
  have hs(i:A.α)(hi:feval E (push i ρ) metaEqD):feval E (push (A.succ i) ρ) metaEqD:=by
    apply (metaEq_eval A P _ _ _ _ _ _ _ _ _ _).mpr
    have hprev: (leP A i K→∀j,leP A j i→beta E a c j=beta E a' c' j)∧
      (leP A i K→∀j,leP A j i→beta E r s j=beta E r' s' j):=
      (metaEq_eval A P _ _ _ _ _ _ _ _ _ _).mp hi
    have hboth(hk:leP A (A.succ i) K):∀j,leP A j (A.succ i)→
        beta E a c j=beta E a' c' j∧beta E r s j=beta E r' s' j:=by
      have hlt:ltP A i K:=(succ_le_lt A C0 _ _).mp hk
      have hle:=lt_le A _ _ hlt
      intro j hj
      rcases (le_succ_cases A C0 _ _).mp hj with hj|rfl
      · exact ⟨hprev.1 hle _ hj,hprev.2 hle _ hj⟩
      · obtain ⟨hl,hr⟩:=hg i hlt
        have hh:=h.2.2 i hlt
        have hh':=h'.2.2 i hlt
        unfold MetaTruth at hh hh'
        rw [hprev.1 hle _ hl,hprev.1 hle _ hr,hprev.2 hle _ hl,hprev.2 hle _ hr] at hh
        exact metaRule_unique A P _ _ _ _ _ _ _ _ _ _ _ hh hh'
    exact ⟨fun hk j hj=>(hboth hk j hj).1,fun hk j hj=>(hboth hk j hj).2⟩
  obtain ⟨ha,hr⟩:=(metaEq_eval A P _ _ _ _ _ _ _ _ _ _).mp (I metaEqD ρ hb hs K)
  intro j hj
  exact ⟨ha (ATG.PAResearch.L2525.le_refl A C0 _) j hj,hr (ATG.PAResearch.L2525.le_refl A C0 _) j hj⟩

#print axioms metaRule_unique
#print axioms metadata_unique
end ATG.PAResearch.R2609
