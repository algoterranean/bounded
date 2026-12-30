import PAValuation2577
namespace ATG.PAResearch.R2585
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2577
open Arithmetic (feval beta push teval)
variable (A : Arithmetic) (P : ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0

structure ArenaTables (A : Arithmetic) where
  oa : A.α
  oc : A.α
  la : A.α
  lc : A.α
  ra : A.α
  rc : A.α
  va : A.α
  vc : A.α

def tableEnv (G : ArenaTables A) : A.Env
| 0=>G.oa | 1=>G.oc | 2=>G.la | 3=>G.lc
| 4=>G.ra | 5=>G.rc | 6=>G.va | _=>G.vc

def numT : Nat → PATerm
| 0 => .zero
| n+1 => .succ (numT n)

def numA : Nat → A.α
| 0 => A.zero
| n+1 => A.succ (numA n)

theorem numT_eval (ρ : A.Env) (n : Nat) :
    teval E ρ (numT n)=numA A n := by
  induction n with
  | zero => rfl
  | succ n ih => change A.succ (teval E ρ (numT n))=A.succ (numA A n); rw [ih]

-- opcode sequence exactly matches actual D2538/R2545 formula arena:
-- 0 false, 1 true, 2 variable, 3 neg, 4 or, 5 and, 6 implication, 7 iff.
-- Values are represented as 0/1; normalized operand indices use zero dummy
-- for inactive operands and succ(raw child ID) for active operands.
def gatePred (op x y v:A.α) : Prop :=
  op=numA A 1 ∨
  (op=numA A 2 ∧ v=oneA A) ∨
  (op=numA A 3 ∧ x≠oneA A) ∨
  (op=numA A 4 ∧ (x=oneA A∨y=oneA A)) ∨
  (op=numA A 5 ∧ x=oneA A∧y=oneA A) ∨
  (op=numA A 6 ∧ (x≠oneA A∨y=oneA A)) ∨
  (op=numA A 7 ∧ ((x=oneA A)↔(y=oneA A)))

def oneD (x:PATerm) : DFormula := .eq x (.succ .zero)
def kindD (op:PATerm) (n:Nat) : DFormula := .eq op (numT n)
def iffD (p q:DFormula) : DFormula := dand (.imp p q) (.imp q p)
def gatePredD (op x y v:PATerm):DFormula :=
  dor (kindD op 1)
  (dor (dand (kindD op 2) (oneD v))
  (dor (dand (kindD op 3) (.neg (oneD x)))
  (dor (dand (kindD op 4) (dor (oneD x) (oneD y)))
  (dor (dand (kindD op 5) (dand (oneD x) (oneD y)))
  (dor (dand (kindD op 6) (dor (.neg (oneD x)) (oneD y)))
       (dand (kindD op 7) (iffD (oneD x) (oneD y))))))))

theorem gatePredD_eval (ρ:A.Env)(op x y v:PATerm):
    feval E ρ (gatePredD op x y v)↔
      gatePred A (teval E ρ op) (teval E ρ x) (teval E ρ y) (teval E ρ v) := by
  unfold gatePredD gatePred iffD
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval]
  unfold kindD oneD
  simp only [Arithmetic.feval, numT_eval A P]
  rw [←iff_iff_implies_and_implies]
  rfl

noncomputable def opAt (G:ArenaTables A)(i:A.α):A.α := beta E G.oa G.oc i
noncomputable def leftAt (G:ArenaTables A)(i:A.α):A.α := beta E G.la G.lc i
noncomputable def rightAt (G:ArenaTables A)(i:A.α):A.α := beta E G.ra G.rc i
noncomputable def varAt (G:ArenaTables A)(i:A.α):A.α := beta E G.va G.vc i

def ArenaOK (G:ArenaTables A)(K:A.α):Prop :=
  ∀i,ltP A i K→ leP A (leftAt A P G i) i ∧ leP A (rightAt A P G i) i

def NodeTruth (G:ArenaTables A)(va vc a c i:A.α):Prop :=
  bitRel A (beta E a c (A.succ i))
    (gatePred A (opAt A P G i) (beta E a c (leftAt A P G i))
      (beta E a c (rightAt A P G i)) (beta E va vc (varAt A P G i)))

-- Free i,a,c,va,vc, opA,opC,leftA,leftC,rightA,rightC,varA,varC.
-- Bind o,l,r,v,x,y,w,z in that order.
def nodeMatrix : DFormula :=
  dand
    (dand
      (dand (dbeta (.var 13) (.var 14) (.var 8) (.var 7))
            (dbeta (.var 15) (.var 16) (.var 8) (.var 6)))
      (dand (dbeta (.var 17) (.var 18) (.var 8) (.var 5))
            (dbeta (.var 19) (.var 20) (.var 8) (.var 4))))
    (dand
      (dand (dbeta (.var 9) (.var 10) (.var 6) (.var 3))
            (dbeta (.var 9) (.var 10) (.var 5) (.var 2)))
      (dand (dbeta (.var 11) (.var 12) (.var 4) (.var 1))
        (dand (dbeta (.var 9) (.var 10) (.succ (.var 8)) (.var 0))
          (bitD (.var 0) (gatePredD (.var 7) (.var 3) (.var 2) (.var 1))))))

def nodeD : DFormula := .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex nodeMatrix)))))))

def nodeEnv (G:ArenaTables A)(va vc a c i:A.α):A.Env :=
  push i (push a (push c (push va (push vc (tableEnv A G)))))

theorem nodeD_eval (G:ArenaTables A)(va vc a c i:A.α):
  feval E (nodeEnv A G va vc a c i) nodeD ↔ NodeTruth A P G va vc a c i := by
  unfold nodeD NodeTruth
  change (∃o l r v x y w z,feval E
    (push z (push w (push y (push x (push v (push r (push l (push o (nodeEnv A G va vc a c i))))))))) nodeMatrix) ↔ _
  simp only [nodeMatrix,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,bitD_eval A P,gatePredD_eval A P]
  simp [nodeEnv,tableEnv,teval,push,opAt,leftAt,rightAt,varAt]
  constructor
  · rintro ⟨o,l,r,v,⟨⟨ho,hl⟩,hr,hv⟩,x,y,⟨hx,hy⟩,hz⟩
    subst o;subst l;subst r;subst v;subst x;subst y
    exact hz
  · intro h
    exact ⟨_,_,_,_,⟨⟨rfl,rfl⟩,rfl,rfl⟩,_,_,⟨rfl,rfl⟩,h⟩

-- k,K,va,vc,8 descriptors. Prefix code indices 1..k plus dummy 0.
def nodeMap : TS
  | 0=>.var 0
  | 1=>.var 2
  | 2=>.var 1
  | i+3=>.var (i+5)

def arenaBody : DFormula :=
  dand (dbeta (.var 1) (.var 0) .zero .zero)
    (dallBelow (.var 2) (substF nodeMap nodeD))

def arenaPrefix : DFormula := .imp (dle (.var 0) (.var 1)) (.ex (.ex arenaBody))

def arenaEnv (G:ArenaTables A)(va vc K:A.α):A.Env :=
  push K (push va (push vc (tableEnv A G)))

def ArenaHist (G:ArenaTables A)(va vc k a c:A.α):Prop :=
  beta E a c A.zero=A.zero ∧ ∀i,ltP A i k→NodeTruth A P G va vc a c i

theorem arenaBody_eval (G:ArenaTables A)(va vc K k a c:A.α):
  feval E (push c (push a (push k (arenaEnv A G va vc K)))) arenaBody ↔
    ArenaHist A P G va vc k a c := by
  unfold arenaBody ArenaHist
  rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dallBelow_eval E H]
  have hm (i:A.α):Arithmetic.envT E
     (push i (push c (push a (push k (arenaEnv A G va vc K))))) nodeMap =
     nodeEnv A G va vc a c i := by
    funext j;rcases j with _|_|_|j <;> rfl
  simp only [Arithmetic.substF_eval,hm,nodeD_eval A P]
  exact ⟨fun h=>⟨h.1.symm,h.2⟩,fun h=>⟨h.1.symm,h.2⟩⟩

theorem arenaPrefix_eval (G:ArenaTables A)(va vc K k:A.α):
    feval E (push k (arenaEnv A G va vc K)) arenaPrefix ↔
      (leP A k K → ∃a c,ArenaHist A P G va vc k a c) := by
  unfold arenaPrefix
  change (feval E _ (dle _ _)→∃a c,feval E _ arenaBody)↔_
  simp only [Arithmetic.dle_eval E H,arenaBody_eval A P]
  rfl

theorem arena_valuation_completion (G:ArenaTables A)(va vc K:A.α)
    (hG:ArenaOK A P G K):∃a c,ArenaHist A P G va vc K a c := by
  let ρ:=arenaEnv A G va vc K
  obtain ⟨a,c,hzero⟩:=(B).singleton A.zero
  have hb:feval E (push A.zero ρ) arenaPrefix:=
    (arenaPrefix_eval A P G va vc K _).mpr
      (fun _=>⟨a,c,hzero,fun i hi=>False.elim (not_lt_zero A C0 _ hi)⟩)
  have hs(k:A.α)(hk:feval E (push k ρ) arenaPrefix):
    feval E (push (A.succ k) ρ) arenaPrefix := by
    apply (arenaPrefix_eval A P G va vc K _).mpr
    intro hle
    have hlt:ltP A k K:=(succ_le_lt A C0 _ _).mp hle
    obtain ⟨a,c,h0,hrows⟩:=(arenaPrefix_eval A P G va vc K _).mp hk (lt_le A _ _ hlt)
    obtain ⟨v,hv⟩:=bitRel_exists A
      (gatePred A (opAt A P G k) (beta E a c (leftAt A P G k))
        (beta E a c (rightAt A P G k)) (beta E va vc (varAt A P G k)))
    obtain ⟨r,s,hprev,hnew⟩:=(B).append a c k v
    refine ⟨r,s,(hprev _ (zero_le A C0 _)).trans h0,?_⟩
    intro i hi
    rcases (lt_succ_cases A C0 _ _).mp hi with hi|rfl
    · obtain ⟨hl,hr⟩:=hG i (lt_trans A C0 _ _ _ hi hlt)
      have hli:=le_trans A C0 _ _ _ hl (lt_le A _ _ hi)
      have hri:=le_trans A C0 _ _ _ hr (lt_le A _ _ hi)
      unfold NodeTruth
      rw [hprev _ ((succ_le_lt A C0 _ _).mpr hi),hprev _ hli,hprev _ hri]
      exact hrows i hi
    · obtain ⟨hl,hr⟩:=hG i hlt
      unfold NodeTruth
      change beta E r s (A.succ i)=v at hnew
      rw [hnew,hprev _ hl,hprev _ hr]
      exact hv
  exact (arenaPrefix_eval A P G va vc K _).mp (I arenaPrefix ρ hb hs K)
    (ATG.PAResearch.L2525.le_refl A C0 K)

theorem arena_boolean (G:ArenaTables A)(va vc K a c:A.α)
    (hh:ArenaHist A P G va vc K a c):∀i,ltP A i K→
      beta E a c (A.succ i)=A.zero∨beta E a c (A.succ i)=oneA A := by
  intro i hi
  have h:=hh.2 i hi
  unfold NodeTruth bitRel at h
  exact h.elim (fun h=>Or.inr h.2) (fun h=>Or.inl h.2)

#print axioms gatePredD_eval
#print axioms nodeD_eval
#print axioms arenaPrefix_eval
#print axioms arena_valuation_completion
#print axioms arena_boolean

theorem arena_valuation_unique (G:ArenaTables A)(va vc K a c r s:A.α)
    (hg:ArenaOK A P G K)
    (ha:ArenaHist A P G va vc K a c) (hr:ArenaHist A P G va vc K r s) :
    ∀j,leP A j K→beta E a c j=beta E r s j := by
  let ρ:=eqEnv A A.zero a c r s K
  have hb:feval E (push A.zero ρ) eqValPrefixD :=
    (eqValPrefix_eval A P A.zero a c r s K _).mpr (fun _ j hj=>by
      rw [zero_add A C0] at hj
      rcases zero_or_succ A C0 j with rfl|⟨i,rfl⟩
      · exact ha.1.trans hr.1.symm
      · exact False.elim (not_lt_zero A C0 i ((succ_le_lt A C0 _ _).mp hj)))
  have hs(k:A.α)(hk:feval E (push k ρ) eqValPrefixD):
      feval E (push (A.succ k) ρ) eqValPrefixD:=by
    apply (eqValPrefix_eval A P A.zero a c r s K _).mpr
    intro hk' j hj
    rw [zero_add A C0] at hj
    have hlt:ltP A k K:=(succ_le_lt A C0 _ _).mp hk'
    have hp:∀j,leP A j k→beta E a c j=beta E r s j:=by
      intro j hj
      apply (eqValPrefix_eval A P A.zero a c r s K _).mp hk (lt_le A _ _ hlt)
      rwa [zero_add A C0]
    rcases (le_succ_cases A C0 _ _).mp hj with hj|rfl
    · exact hp j hj
    · obtain ⟨hl,hr'⟩:=hg k hlt
      have h1:=ha.2 k hlt
      have h2:=hr.2 k hlt
      unfold NodeTruth at h1 h2
      rw [hp _ hl,hp _ hr'] at h1
      exact bitRel_unique A h1 h2
  intro j hj
  apply (eqValPrefix_eval A P A.zero a c r s K _).mp (I eqValPrefixD ρ hb hs K)
    (ATG.PAResearch.L2525.le_refl A C0 K)
  rwa [zero_add A C0]

include P in
theorem numA_injective (m n:Nat)(h:numA A m=numA A n):m=n:=by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact False.elim ((C0).noZero _ h.symm)
  | succ m ih =>
    cases n with
    | zero => exact False.elim ((C0).noZero _ h)
    | succ n => exact congrArg Nat.succ (ih n ((C0).inj _ _ h))

-- Exact truth condition on the eight actually accepted arena opcodes.
include P in
theorem gatePred_native (op : Nat) (x y v:A.α) :
  op < 8 →
  (gatePred A (numA A op) x y v ↔
    match op with
    | 0=>False
    | 1=>True
    | 2=>v=oneA A
    | 3=>x≠oneA A
    | 4=>x=oneA A∨y=oneA A
    | 5=>x=oneA A∧y=oneA A
    | 6=>x≠oneA A∨y=oneA A
    | 7=> (x=oneA A↔y=oneA A)
    | _=>False) := by
  intro h
  have hc(m n:Nat):numA A m=numA A n↔m=n:=
    ⟨numA_injective A P m n,fun h=>congrArg (numA A) h⟩
  have hs:op=0∨op=1∨op=2∨op=3∨op=4∨op=5∨op=6∨op=7:=by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [gatePred,hc]

#print axioms arena_valuation_unique
#print axioms gatePred_native

include P in
theorem bitRel_one (v:A.α)(p:Prop)(h:bitRel A v p):v=oneA A↔p := by
  rcases h with ⟨hp,rfl⟩|⟨hn,rfl⟩
  · exact ⟨fun _=>hp,fun _=>rfl⟩
  · exact ⟨fun h=>False.elim ((C0).noZero _ h.symm),fun hp=>False.elim (hn hp)⟩

theorem node_truth_iff (G:ArenaTables A)(va vc K a c:A.α)
    (hh:ArenaHist A P G va vc K a c)(i:A.α)(hi:ltP A i K):
    beta E a c (A.succ i)=oneA A ↔
      gatePred A (opAt A P G i) (beta E a c (leftAt A P G i))
        (beta E a c (rightAt A P G i)) (beta E va vc (varAt A P G i)) :=
  bitRel_one A P _ _ (hh.2 i hi)

#print axioms node_truth_iff
end ATG.PAResearch.R2585
