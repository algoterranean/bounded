import ArenaProof2585
set_option linter.unusedSimpArgs false
namespace ATG.PAResearch.R2593
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585 EFNative2545
open Arithmetic (feval beta push)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "I" => expanded_induction A C0

-- Reverse fold exactly matches original D2538/R2545:
-- clause false then OR(lit_i, suffix); conjunction true then AND(clause_i,suffix).
def foldEnv (l r:A.α):Nat→A.α
  | 0=>l | _=>r

def foldPat (andMode:Bool):Pat :=
  if andMode then .conj (.slot 0) (.slot 1) else .disj (.slot 0) (.slot 1)

def FoldMatch (G:ArenaTables A)(K N ta tc la lc:A.α)(andMode:Bool):Prop :=
  PatMatch A P G K (fun _=>A.zero) (if andMode then .top else .bot)
      (lineAt A P ta tc A.zero) ∧
  ∀i,ltP A i N→PatMatch A P G K
    (foldEnv A (lineAt A P la lc i) (lineAt A P ta tc i))
    (foldPat andMode) (lineAt A P ta tc (A.succ i))

theorem fold_step (G:ArenaTables A)(va vc K a c N ta tc la lc:A.α)(andMode:Bool)
    (hh:ArenaHist A P G va vc K a c)(hf:FoldMatch A P G K N ta tc la lc andMode)
    (i:A.α)(hi:ltP A i N):
    nodeBool A P a c (lineAt A P ta tc (A.succ i)) =
      if andMode then (nodeBool A P a c (lineAt A P la lc i) &&
        nodeBool A P a c (lineAt A P ta tc i))
      else (nodeBool A P a c (lineAt A P la lc i) ||
        nodeBool A P a c (lineAt A P ta tc i)) := by
  rw [match_truth A P G va vc K a c _ hh (hf.2 i hi)]
  cases andMode <;> rfl

theorem fold_base (G:ArenaTables A)(va vc K a c N ta tc la lc:A.α)(andMode:Bool)
    (hh:ArenaHist A P G va vc K a c)(hf:FoldMatch A P G K N ta tc la lc andMode):
    nodeBool A P a c (lineAt A P ta tc A.zero)=andMode := by
  rw [match_truth A P G va vc K a c _ hh hf.1]
  cases andMode <;> rfl

-- node truth for beta-coded node roster index i; exact arithmetical formula.
def truthD (i a c la lc:PATerm):DFormula :=
  .ex (dand (dbeta (liftT la) (liftT lc) (liftT i) (.var 0))
       (dbeta (liftT a) (liftT c) (.succ (.var 0)) (.succ .zero)))

theorem truthD_eval (ρ:A.Env)(i a c la lc:PATerm):
    feval E ρ (truthD i a c la lc)↔
      LineTrue A P (Arithmetic.teval E ρ a) (Arithmetic.teval E ρ c)
      (Arithmetic.teval E ρ la) (Arithmetic.teval E ρ lc) (Arithmetic.teval E ρ i):=by
  unfold truthD LineTrue lineAt
  rw [nodeBool_true]
  change (∃j,feval E (push j ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.liftT_eval]
  constructor
  · rintro ⟨j,hj,ht⟩
    change j=beta E (Arithmetic.teval E ρ la) (Arithmetic.teval E ρ lc) (Arithmetic.teval E ρ i) at hj
    rw [←hj]
    exact ht.symm
  · intro h
    exact ⟨_,rfl,h.symm⟩

def foldBodyD (andMode:Bool):DFormula :=
  if andMode then dallBelow (.var 0)
    (truthD (.var 0) (.var 3) (.var 4) (.var 7) (.var 8))
  else dexBelow (.var 0)
    (truthD (.var 0) (.var 3) (.var 4) (.var 7) (.var 8))

-- free k0,N1,a2,c3,ta4,tc5,la6,lc7
def foldInvariantD (andMode:Bool):DFormula :=
  .imp (dle (.var 0) (.var 1))
    (ATG.PAResearch.R2585.iffD
      (truthD (.var 0) (.var 2) (.var 3) (.var 4) (.var 5))
      (foldBodyD andMode))

def foldDEnv (N a c ta tc la lc:A.α):A.Env
  | 0=>N | 1=>a | 2=>c | 3=>ta | 4=>tc | 5=>la | _=>lc

def FoldTruth (andMode:Bool)(a c la lc k:A.α):Prop :=
  if andMode then ∀i,ltP A i k→LineTrue A P a c la lc i
  else ∃i,ltP A i k∧LineTrue A P a c la lc i

theorem fold_body_eval (andMode:Bool)(N a c ta tc la lc k:A.α):
    feval E (push k (foldDEnv A N a c ta tc la lc)) (foldBodyD andMode)↔
      FoldTruth A P andMode a c la lc k := by
  cases andMode <;> simp only [foldBodyD,FoldTruth,Bool.false_eq_true,if_true,if_false,
    Arithmetic.dallBelow_eval E H,Arithmetic.dexBelow_eval E H,truthD_eval A P] <;> rfl

theorem foldInvariant_eval (andMode:Bool)(N a c ta tc la lc k:A.α):
    feval E (push k (foldDEnv A N a c ta tc la lc)) (foldInvariantD andMode)↔
      (leP A k N → (LineTrue A P a c ta tc k↔FoldTruth A P andMode a c la lc k)) := by
  unfold foldInvariantD ATG.PAResearch.R2585.iffD
  change (feval E _ (dle _ _)→feval E _ (dand _ _))↔_
  rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval]
  change (leP A k N→
    ((feval E _ (truthD _ _ _ _ _)→feval E _ (foldBodyD andMode))∧
     (feval E _ (foldBodyD andMode)→feval E _ (truthD _ _ _ _ _))))↔_
  rw [truthD_eval A P,fold_body_eval A P]
  change (_→(_→_)∧(_→_))↔_
  exact ⟨fun h hi=>⟨(h hi).1,(h hi).2⟩,fun h hi=>⟨(h hi).mp,(h hi).mpr⟩⟩

theorem fold_truth_base (andMode:Bool)(a c la lc:A.α):
    FoldTruth A P andMode a c la lc A.zero↔andMode=true:=by
  cases andMode with
  | false =>
    unfold FoldTruth
    simp only [if_false,Bool.false_eq_true]
    exact ⟨fun ⟨i,h,_⟩=>not_lt_zero A C0 _ h,False.elim⟩
  | true =>
    unfold FoldTruth
    simp only [if_true]
    exact ⟨fun _=>True.intro,fun _ i h=>False.elim (not_lt_zero A C0 _ h)⟩

theorem foldTruth_succ (andMode:Bool)(a c la lc k:A.α):
    FoldTruth A P andMode a c la lc (A.succ k) ↔
      if andMode then (LineTrue A P a c la lc k∧FoldTruth A P andMode a c la lc k)
      else (LineTrue A P a c la lc k∨FoldTruth A P andMode a c la lc k):=by
  cases andMode with
  | false =>
    simp only [FoldTruth,if_false]
    constructor
    · rintro ⟨i,hi,hv⟩
      rcases (lt_succ_cases A C0 _ _).mp hi with hi|rfl
      · exact Or.inr ⟨i,hi,hv⟩
      · exact Or.inl hv
    · rintro (h|⟨i,hi,hv⟩)
      · exact ⟨k,lt_self_succ A C0 _,h⟩
      · exact ⟨i,(lt_succ_cases A C0 _ _).mpr (Or.inl hi),hv⟩
  | true =>
    simp only [FoldTruth,if_true]
    constructor
    · intro h
      exact ⟨h k (lt_self_succ A C0 _),fun i hi=>h i ((lt_succ_cases A C0 _ _).mpr (Or.inl hi))⟩
    · rintro ⟨h,hp⟩ i hi
      rcases (lt_succ_cases A C0 _ _).mp hi with hi|rfl
      · exact hp i hi
      · exact h

theorem actual_fold_meaning (G:ArenaTables A)(va vc K a c N ta tc la lc:A.α)(andMode:Bool)
    (hh:ArenaHist A P G va vc K a c)(hf:FoldMatch A P G K N ta tc la lc andMode):
    LineTrue A P a c ta tc N↔FoldTruth A P andMode a c la lc N := by
  let ρ:=foldDEnv A N a c ta tc la lc
  have hb:feval E (push A.zero ρ) (foldInvariantD andMode):=
    (foldInvariant_eval A P _ _ _ _ _ _ _ _ _).mpr (fun _=>by
      unfold LineTrue
      rw [fold_base A P G va vc K a c N ta tc la lc andMode hh hf,
        fold_truth_base A P andMode a c la lc])
  have hs(k:A.α)(hk:feval E (push k ρ) (foldInvariantD andMode)):
    feval E (push (A.succ k) ρ) (foldInvariantD andMode):=by
    apply (foldInvariant_eval A P _ _ _ _ _ _ _ _ _).mpr
    intro hle
    have hlt:ltP A k N:=(succ_le_lt A C0 _ _).mp hle
    have hp:LineTrue A P a c ta tc k↔FoldTruth A P andMode a c la lc k:=
      (foldInvariant_eval A P _ _ _ _ _ _ _ _ k).mp hk (lt_le A _ _ hlt)
    have hstep:=fold_step A P G va vc K a c N ta tc la lc andMode hh hf k hlt
    rw [foldTruth_succ A P]
    unfold LineTrue at hp ⊢
    rw [hstep]
    cases andMode <;> simp [hp]
  exact (foldInvariant_eval A P _ _ _ _ _ _ _ _ _).mp (I (foldInvariantD andMode) ρ hb hs N)
    (ATG.PAResearch.L2525.le_refl A C0 _)

#print axioms fold_step
#print axioms truthD_eval
#print axioms foldInvariant_eval
#print axioms actual_fold_meaning
end ATG.PAResearch.R2593
