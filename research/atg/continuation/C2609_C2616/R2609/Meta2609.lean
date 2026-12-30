import ArenaProject2609
namespace ATG.PAResearch.R2609
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585 ATG.PAResearch.R2601
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P
local notation "G0" => actualWordGraphs E H B I Q (expanded_length_laws A C0)

def maxRel (x y z:A.α):Prop :=
  (leP A y x∧z=x)∨(leP A x y∧z=y)

include P in
theorem maxRel_total (x y:A.α):∃z,maxRel A x y z:=by
  rcases trichotomy A C0 x y with hl|he|hr
  · exact ⟨y,Or.inr ⟨lt_le A _ _ hl,rfl⟩⟩
  · subst y;exact ⟨x,Or.inl ⟨ATG.PAResearch.L2525.le_refl A C0 _,rfl⟩⟩
  · exact ⟨x,Or.inl ⟨lt_le A _ _ hr,rfl⟩⟩

include P in
theorem maxRel_unique (x y z z':A.α)(h:maxRel A x y z)(h':maxRel A x y z'):z=z':=by
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases h' with ⟨h',rfl⟩|⟨h',rfl⟩
  · rfl
  · exact le_antisymm A C0 _ _ h' h
  · exact le_antisymm A C0 _ _ h' h
  · rfl

-- Exact historical pushNode arithmetic, for valid opcode.
-- For variable v>0, 2+log2(v)=1+bitLength(v), the actual length graph.
def MetaRule (op v ln ls rs lm rm z m:A.α):Prop :=
  ((op=numA A 0∨op=numA A 1)∧z=oneA A∧m=A.zero)∨
  (op=numA A 2∧z=A.succ ln∧m=v)∨
  (op=numA A 3∧z=A.succ ls∧m=lm)∨
  ((op=numA A 4∨op=numA A 5∨op=numA A 6∨op=numA A 7)∧
    z=A.succ (A.add ls rs)∧maxRel A lm rm m)

def tagOK (op:A.α):Prop :=
  op=numA A 0∨op=numA A 1∨op=numA A 2∨op=numA A 3∨
  op=numA A 4∨op=numA A 5∨op=numA A 6∨op=numA A 7

include P in
theorem metaRule_total (op v ln ls rs lm rm:A.α)(h:tagOK A op):
    ∃z m,MetaRule A op v ln ls rs lm rm z m:=by
  rcases h with h|h|h|h|h|h|h|h
  · exact ⟨oneA A,A.zero,Or.inl ⟨Or.inl h,rfl,rfl⟩⟩
  · exact ⟨oneA A,A.zero,Or.inl ⟨Or.inr h,rfl,rfl⟩⟩
  · exact ⟨A.succ ln,v,Or.inr (Or.inl ⟨h,rfl,rfl⟩)⟩
  · exact ⟨A.succ ls,lm,Or.inr (Or.inr (Or.inl ⟨h,rfl,rfl⟩))⟩
  all_goals
    obtain ⟨m,hm⟩:=maxRel_total A P lm rm
    refine ⟨A.succ (A.add ls rs),m,Or.inr (Or.inr (Or.inr ⟨?_,rfl,hm⟩))⟩
    simp [h]

theorem parsed_tags (G:ArenaTables A)(w b K ua uc:A.α)(h:ParsedArenaRows A P G w b K ua uc):
  ∀i,ltP A i K→tagOK A (opAt A P G i):=by
  intro i hi
  obtain ⟨p,hp,hr⟩:=h i hi
  rcases hr with ⟨ho,_,_,_,_⟩|⟨ho,_,_,_,_⟩|⟨ho,_⟩|⟨ho,_⟩
  · rcases ho with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ho))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ho)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ho)))

def maxD (x y z:PATerm):DFormula :=
  dor (dand (dle y x) (.eq z x)) (dand (dle x y) (.eq z y))

def metaRuleD (op v ln ls rs lm rm z m:PATerm):DFormula :=
  dor (dand (dor (codeD op 0) (codeD op 1)) (dand (.eq z (.succ .zero)) (.eq m .zero)))
    (dor (dand (codeD op 2) (dand (.eq z (.succ ln)) (.eq m v)))
      (dor (dand (codeD op 3) (dand (.eq z (.succ ls)) (.eq m lm)))
        (dand (binaryD op) (dand (.eq z (.succ (.add ls rs))) (maxD lm rm m)))))

theorem metaRuleD_eval (ρ:A.Env)(op v ln ls rs lm rm z m:PATerm):
    feval E ρ (metaRuleD op v ln ls rs lm rm z m)↔
    MetaRule A (teval E ρ op) (teval E ρ v) (teval E ρ ln) (teval E ρ ls)
      (teval E ρ rs) (teval E ρ lm) (teval E ρ rm) (teval E ρ z) (teval E ρ m) := by
  unfold metaRuleD MetaRule maxD maxRel codeD
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,binaryD_eval A P,Arithmetic.dle_eval E H,
    Arithmetic.feval,numT_eval A P]
  rfl

def MetaTruth (G:ArenaTables A)(a c r s i:A.α):Prop :=
  MetaRule A (opAt A P G i) (varAt A P G i) ((M).length (varAt A P G i))
    (beta E a c (leftAt A P G i)) (beta E a c (rightAt A P G i))
    (beta E r s (leftAt A P G i)) (beta E r s (rightAt A P G i))
    (beta E a c (A.succ i)) (beta E r s (A.succ i))

-- Free i,a,c,r,s,G eight fields. Bind o,l,rr,v,ls,rs,lm,rm,ln,z,m.
-- After bind m0,z1,ln2,rm3,lm4,rs5,ls6,v7,rr8,l9,o10,i11,a12,c13,r14,s15,
-- opA16,opC17,lA18,lC19,rA20,rC21,vA22,vC23.
def metaMatrixD : DFormula :=
  dand
    (dand (dand (dbeta (.var 16) (.var 17) (.var 11) (.var 10))
                (dbeta (.var 18) (.var 19) (.var 11) (.var 9)))
          (dand (dbeta (.var 20) (.var 21) (.var 11) (.var 8))
                (dbeta (.var 22) (.var 23) (.var 11) (.var 7))))
    (dand
      (dand (dand (dbeta (.var 12) (.var 13) (.var 9) (.var 6))
                  (dbeta (.var 12) (.var 13) (.var 8) (.var 5)))
            (dand (dbeta (.var 14) (.var 15) (.var 9) (.var 4))
                  (dbeta (.var 14) (.var 15) (.var 8) (.var 3))))
      (dand (lenD (.var 7) (.var 2))
        (dand (dand (dbeta (.var 12) (.var 13) (.succ (.var 11)) (.var 1))
                    (dbeta (.var 14) (.var 15) (.succ (.var 11)) (.var 0)))
          (metaRuleD (.var 10) (.var 7) (.var 2) (.var 6) (.var 5)
            (.var 4) (.var 3) (.var 1) (.var 0)))))

def metaRowD : DFormula := .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex metaMatrixD))))))))))

def metaRowEnv (G:ArenaTables A)(a c r s i:A.α):A.Env :=
  push i (push a (push c (push r (push s (tableEnv A G)))))

theorem metaRowD_eval (G:ArenaTables A)(a c r s i:A.α):
    feval E (metaRowEnv A G a c r s i) metaRowD↔MetaTruth A P G a c r s i:=by
  unfold metaRowD MetaTruth
  change (∃o l rr v ls rs lm rm ln z m,feval E
    (push m (push z (push ln (push rm (push lm (push rs (push ls (push v (push rr (push l (push o (metaRowEnv A G a c r s i)))))))))))) metaMatrixD)↔_
  simp only [metaMatrixD,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,lenD_graph E H Q G0,metaRuleD_eval A P]
  simp [metaRowEnv,tableEnv,teval,push,opAt,leftAt,rightAt,varAt]
  rfl

#print axioms metaRuleD_eval
#print axioms metaRowD_eval

def metaMap : TS
  | 0=>.var 0 | 1=>.var 4 | 2=>.var 3 | 3=>.var 2 | 4=>.var 1
  | j+5=>.var (j+7)

def metaBodyD : DFormula :=
  dand (dbeta (.var 3) (.var 2) .zero .zero)
    (dand (dbeta (.var 1) (.var 0) .zero .zero)
      (dallBelow (.var 4) (substF metaMap metaRowD)))

def metaPrefixD : DFormula :=
  .imp (dle (.var 0) (.var 1)) (.ex (.ex (.ex (.ex metaBodyD))))

def metaEnv (G:ArenaTables A)(K:A.α):A.Env :=push K (tableEnv A G)

def MetaHist (G:ArenaTables A)(k a c r s:A.α):Prop :=
  beta E a c A.zero=A.zero∧beta E r s A.zero=A.zero∧
  ∀i,ltP A i k→MetaTruth A P G a c r s i

theorem metaBody_eval (G:ArenaTables A)(K k a c r s:A.α):
    feval E (push s (push r (push c (push a (push k (metaEnv A G K)))))) metaBodyD↔
      MetaHist A P G k a c r s:=by
  unfold metaBodyD MetaHist
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H,
    Arithmetic.dallBelow_eval E H]
  have hm(i:A.α):Arithmetic.envT E
    (push i (push s (push r (push c (push a (push k (metaEnv A G K))))))) metaMap=
      metaRowEnv A G a c r s i:=by
    funext j;rcases j with _|_|_|_|_|j <;> rfl
  simp only [Arithmetic.substF_eval,hm,metaRowD_eval A P]
  exact ⟨fun h=>⟨h.1.symm,h.2.1.symm,h.2.2⟩,fun h=>⟨h.1.symm,h.2.1.symm,h.2.2⟩⟩

theorem metaPrefix_eval (G:ArenaTables A)(K k:A.α):
    feval E (push k (metaEnv A G K)) metaPrefixD↔
      (leP A k K→∃a c r s,MetaHist A P G k a c r s):=by
  unfold metaPrefixD
  change (feval E _ (dle _ _)→∃a c r s,feval E _ metaBodyD)↔_
  simp only [Arithmetic.dle_eval E H,metaBody_eval A P]
  rfl

theorem metadata_total (G:ArenaTables A)(K:A.α)(hG:ArenaOK A P G K)
    (tags:∀i,ltP A i K→tagOK A (opAt A P G i)):
    ∃a c r s,MetaHist A P G K a c r s:=by
  let ρ:=metaEnv A G K
  obtain ⟨a,c,h0⟩:=(B).singleton A.zero
  have hb:feval E (push A.zero ρ) metaPrefixD:=
    (metaPrefix_eval A P _ _ _).mpr (fun _=>⟨a,c,a,c,h0,h0,fun i hi=>False.elim (not_lt_zero A C0 _ hi)⟩)
  have hs(k:A.α)(hk:feval E (push k ρ) metaPrefixD):
    feval E (push (A.succ k) ρ) metaPrefixD:=by
    apply (metaPrefix_eval A P _ _ _).mpr
    intro hle
    have hlt:ltP A k K:=(succ_le_lt A C0 _ _).mp hle
    obtain ⟨a,c,r,s,h0,h1,hrows⟩:=(metaPrefix_eval A P _ _ _).mp hk (lt_le A _ _ hlt)
    obtain ⟨z,m,hm⟩:=metaRule_total A P (opAt A P G k) (varAt A P G k)
      ((M).length (varAt A P G k)) (beta E a c (leftAt A P G k)) (beta E a c (rightAt A P G k))
      (beta E r s (leftAt A P G k)) (beta E r s (rightAt A P G k)) (tags k hlt)
    obtain ⟨p,q,hprev,hnew⟩:=(B).append a c k z
    obtain ⟨d,e,hprev',hnew'⟩:=(B).append r s k m
    refine ⟨p,q,d,e,(hprev _ (zero_le A C0 _)).trans h0,
      (hprev' _ (zero_le A C0 _)).trans h1,?_⟩
    intro i hi
    rcases (lt_succ_cases A C0 _ _).mp hi with hi|rfl
    · obtain ⟨hl,hr⟩:=hG i (lt_trans A C0 _ _ _ hi hlt)
      have hli:=le_trans A C0 _ _ _ hl (lt_le A _ _ hi)
      have hri:=le_trans A C0 _ _ _ hr (lt_le A _ _ hi)
      have hzi:leP A (A.succ i) k:=(succ_le_lt A C0 _ _).mpr hi
      unfold MetaTruth
      rw [hprev _ hli,hprev _ hri,hprev' _ hli,hprev' _ hri,hprev _ hzi,hprev' _ hzi]
      exact hrows i hi
    · obtain ⟨hl,hr⟩:=hG i hlt
      unfold MetaTruth
      change beta E p q (A.succ i)=z at hnew
      change beta E d e (A.succ i)=m at hnew'
      rw [hnew,hnew',hprev _ hl,hprev _ hr,hprev' _ hl,hprev' _ hr]
      exact hm
  exact (metaPrefix_eval A P _ _ _).mp (I metaPrefixD ρ hb hs K)
    (ATG.PAResearch.L2525.le_refl A C0 _)

theorem parsed_metadata (G:ArenaTables A)(w b K ua uc:A.α)
    (h:ParsedArenaRows A P G w b K ua uc):
    ∃a c r s,MetaHist A P G K a c r s:=
  metadata_total A P G K (parsed_arena_ok A P G w b K ua uc h)
    (parsed_tags A P G w b K ua uc h)

#print axioms metaBody_eval
#print axioms metaPrefix_eval
#print axioms metadata_total
#print axioms parsed_metadata
end ATG.PAResearch.R2609
