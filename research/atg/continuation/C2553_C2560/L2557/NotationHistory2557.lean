import NotationRow2557
namespace ATG.PAResearch.L2557
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0

def rowMap : TS
  | 0=>.var 0
  | 1=>.var 1
  | 2=>.var 3
  | 3=>.var 2
  | i+4=>.var (i+5)

-- Free prefix bound k0, parameters1; c0,a1,k2 after pair bound.
-- i0,c1,a2,k3,params4 then v0,i1,c2,a3,k4,params5.
def histBody {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1)) : DFormula :=
  dallBelow (.succ (.var 2)) (.ex (dand
    (dbeta (.var 3) (.var 2) (.var 1) (.var 0))
    (substF rowMap (rowD A g h0 h1 b))))

def histD {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1)) : DFormula :=
  .ex (.ex (histBody A g h0 h1 b))

def History {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (k a c:A.α) : Prop :=
  ∀i,leP A i k→beta E a c i=rowRun A P g h0 h1 b x i a c

theorem histBody_eval {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (ρ:A.Env) :
    feval E ρ (histBody A g h0 h1 b) ↔
      History A P g h0 h1 b (fun i=>ρ (i.val+3)) (ρ 2) (ρ 1) (ρ 0) := by
  unfold histBody History
  rw [Arithmetic.dallBelow_eval E H]
  constructor
  · intro h i hi
    obtain ⟨v,hv⟩:=h i ((lt_succ_le A C0 _ _).mpr hi)
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.substF_eval,rowD_eval A P] at hv
    have he1:v=beta E (ρ 1) (ρ 0) i:=hv.1
    have h2:v=rowRun A P g h0 h1 b (fun i=>ρ (i.val+3)) i (ρ 1) (ρ 0):=hv.2
    exact he1.symm.trans h2
  · intro h i hi
    refine ⟨beta E (ρ 1) (ρ 0) i,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.substF_eval,rowD_eval A P]
    exact ⟨rfl,h i ((lt_succ_le A C0 _ _).mp hi)⟩

theorem histD_eval {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (k:A.α) (ρ:A.Env) :
    feval E (push k ρ) (histD A g h0 h1 b) ↔
      ∃a c,History A P g h0 h1 b (fun i=>ρ i.val) k a c := by
  unfold histD
  change (∃a c,feval E (push c (push a (push k ρ))) (histBody A g h0 h1 b))↔_
  simp only [histBody_eval A P]
  rfl

theorem row_zero {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (a c:A.α) :
    rowRun A P g h0 h1 b x A.zero a c=capRun A (g.run x) (b.run (fpush A.zero x)) := by
  classical
  simp [rowRun]

theorem row_agree {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (i a c r s:A.α)
    (h: i≠A.zero→beta E a c ((Q).half i)=beta E r s ((Q).half i)) :
    rowRun A P g h0 h1 b x i a c=rowRun A P g h0 h1 b x i r s := by
  classical
  by_cases hi:i=A.zero
  · subst i; simp only [row_zero]
  · simp only [rowRun,if_neg hi,h hi]

theorem half_lt (i:A.α) (hi:i≠A.zero):ltP A ((Q).half i) i := by
  have hp:ltP A A.zero i:=(zero_or_pos A C0 _).resolve_left hi
  exact (succ_le_lt A C0 _ _).mp (half_succ_le A C0 i hp)

theorem history_exists {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (ρ:A.Env) (k:A.α) :
    ∃a c,History A P g h0 h1 b (fun i=>ρ i.val) k a c := by
  let x:Fin n→A.α:=fun i=>ρ i.val
  obtain ⟨a,c,hzero⟩:=(B).singleton (capRun A (g.run x) (b.run (fpush A.zero x)))
  have hb:feval E (push A.zero ρ) (histD A g h0 h1 b) := by
    apply (histD_eval A P g h0 h1 b _ _).mpr
    refine ⟨a,c,?_⟩
    intro i hi
    have hz:i=A.zero:=ATG.PAResearch.L2525.le_antisymm A C0 _ _ hi (zero_le A C0 _)
    subst i
    rw [row_zero]
    exact hzero
  have step (k:A.α) (hk:feval E (push k ρ) (histD A g h0 h1 b)) :
      feval E (push (A.succ k) ρ) (histD A g h0 h1 b) := by
    obtain ⟨a,c,h⟩:=(histD_eval A P g h0 h1 b _ _).mp hk
    obtain ⟨r,s,hprev,hnew⟩:=(B).append a c k (rowRun A P g h0 h1 b x (A.succ k) a c)
    apply (histD_eval A P g h0 h1 b _ _).mpr
    refine ⟨r,s,?_⟩
    intro i hi
    rcases (le_lt_or_eq A C0 _ _).mp hi with hlt|rfl
    · have hik:leP A i k:=(lt_succ_le A C0 _ _).mp hlt
      rw [hprev _ hik,h i hik]
      apply row_agree A P
      intro hn
      exact (hprev _ (le_trans A C0 _ _ _ (lt_le A _ _ (half_lt A P _ hn)) hik)).symm
    · change beta E r s (A.succ k)=rowRun A P g h0 h1 b x (A.succ k) a c at hnew
      rw [hnew]
      apply row_agree A P
      intro hn
      exact (hprev _ ((lt_succ_le A C0 _ _).mp (half_lt A P _ hn))).symm
  exact (histD_eval A P g h0 h1 b _ _).mp (I (histD A g h0 h1 b) ρ hb step k)

theorem history_unique {n:Nat} (g:LiteralFn A n) (h0 h1:LiteralFn A (n+2)) (b:LiteralFn A (n+1))
    (x:Fin n→A.α) (k a c r s:A.α)
    (ha:History A P g h0 h1 b x k a c) (hr:History A P g h0 h1 b x k r s) :
    ∀i,leP A i k→beta E a c i=beta E r s i := by
  let ρ:=compareEnv E k a c r s
  have step (i:A.α) (ih:∀j,ltP A j i→feval E (push j ρ) equalPrefixD) :
      feval E (push i ρ) equalPrefixD := by
    apply (equalPrefixD_internal E H _).mpr
    intro hi
    change beta E a c i=beta E r s i
    rw [ha i hi,hr i hi]
    apply row_agree A P
    intro hn
    exact (equalPrefixD_internal E H _).mp (ih _ (half_lt A P _ hn))
      (le_trans A C0 _ _ _ (lt_le A _ _ (half_lt A P _ hn)) hi)
  intro i hi
  exact (equalPrefixD_internal E H _).mp
    (strong_literal_induction A P equalPrefixD ρ step i) hi

#print axioms histBody_eval
#print axioms history_exists
#print axioms history_unique
end ATG.PAResearch.L2557
