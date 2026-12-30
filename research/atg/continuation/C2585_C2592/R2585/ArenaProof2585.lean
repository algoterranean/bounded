import ArenaPat2585
namespace ATG.PAResearch.R2585
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2577 EFNative2545
open Arithmetic (feval beta push)
variable (A : Arithmetic) (P : ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "I" => expanded_induction A C0

def VarMatch (G:ArenaTables A)(K i v:A.α):Prop :=
  ltP A i K ∧ opAt A P G i=numA A 2 ∧ varAt A P G i=v

def SignedMatch (G:ArenaTables A)(K i v s:A.α):Prop :=
  (s=oneA A ∧ VarMatch A P G K i v) ∨
  (s=A.zero ∧ ∃j,VarMatch A P G K j v ∧
    ltP A i K ∧ opAt A P G i=numA A 3 ∧ leftAt A P G i=A.succ j)

theorem var_match_truth (G:ArenaTables A)(va vc K a c i v:A.α)
    (hh:ArenaHist A P G va vc K a c)(hm:VarMatch A P G K i v):
    nodeBool A P a c i=true ↔ beta E va vc v=oneA A:=by
  obtain ⟨hi,ho,hv⟩:=hm
  have h:=native_truth A P G va vc K a c i hh hi 2 (by decide) ho
  simpa [hv] using h

theorem signed_match_truth (G:ArenaTables A)(va vc K a c i v s:A.α)
    (hh:ArenaHist A P G va vc K a c)(hm:SignedMatch A P G K i v s)
    (hv:beta E va vc v=A.zero∨beta E va vc v=oneA A):
    nodeBool A P a c i=true ↔ beta E va vc v=s := by
  rcases hm with ⟨rfl,hm⟩|⟨rfl,j,hj,hi,ho,hl⟩
  · exact var_match_truth A P G va vc K a c i v hh hm
  · have h:=native_truth A P G va vc K a c i hh hi 3 (by decide) ho
    simp only [hl] at h
    rw [h]
    simp only [ne_eq,←nodeBool_true A P,var_match_truth A P G va vc K a c j v hh hj]
    rcases hv with h|h
    · rw [h]
      simp [Ne.symm ((C0).noZero A.zero),oneA]
    · rw [h]
      simp [(C0).noZero A.zero,oneA]

def extPat : Pat := .iff (.slot 0) (.conj (.slot 1) (.slot 2))

def extEnv (z l r:A.α):Nat→A.α
  | 0=>z | 1=>l | _=>r

theorem native_extension_line_sound
    (G:ArenaTables A)(T:GateTables A)(va vc K a c base oldA oldC count i f z l r:A.α)
    (hh:ArenaHist A P G va vc K a c)
    (hT:GateOK A P T base count)
    (ht:GateHist A P T base oldA oldC count va vc)
    (old:∀j,leP A j base→beta E oldA oldC j=A.zero∨beta E oldA oldC j=oneA A)
    (hi:ltP A i count)
    (hcon:PatMatch A P G K (extEnv A z l r) extPat f)
    (hz:VarMatch A P G K z (A.succ (A.add base i)))
    (hl:SignedMatch A P G K l (idxL A P T i) (signL A P T i))
    (hr:SignedMatch A P G K r (idxR A P T i) (signR A P T i)) :
    nodeBool A P a c f=true := by
  obtain ⟨hL,hR,_,_⟩:=hT i hi
  have hle:=add_lt_mono_left A C0 i count base hi
  have hL':=le_trans A C0 _ _ _ hL (lt_le A _ _ hle)
  have hR':=le_trans A C0 _ _ _ hR (lt_le A _ _ hle)
  have hbool:=gate_hist_boolean A P T base oldA oldC count va vc ht old
  have hleft:=signed_match_truth A P G va vc K a c l _ _ hh hl (hbool _ hL')
  have hright:=signed_match_truth A P G va vc K a c r _ _ hh hr (hbool _ hR')
  have hz':=var_match_truth A P G va vc K a c z _ hh hz
  have hgate:=bitRel_one A P _ _ (ht.2 i hi)
  unfold RowTruth at hgate
  rw [match_truth A P G va vc K a c _ hh hcon]
  simp only [extPat,pval,extEnv]
  have hiff : nodeBool A P a c z=true ↔
      nodeBool A P a c l=true ∧ nodeBool A P a c r=true := by
    rw [hz',hleft,hright,hgate]
  rcases hzv:nodeBool A P a c z <;> rcases hlv:nodeBool A P a c l <;>
    rcases hrv:nodeBool A P a c r <;> simp_all

noncomputable def lineAt (la lc i:A.α):A.α:=beta E la lc i
def LineTrue (a c la lc i:A.α):Prop:=nodeBool A P a c (lineAt A P la lc i)=true

-- Checked boundary: one row is either a matched actual standard inference
-- with every referenced premise among earlier line numbers, or a true
-- extension from the completed actual extension gate valuation.
def NativeRuleRow (G:ArenaTables A)(K la lc i:A.α):Prop :=
  ∃ (r:Nat)(hr:r<rules.size)(env:Nat→A.α),
    PatMatch A P G K env rules[r].2.2 (lineAt A P la lc i) ∧
    ∀p∈rules[r].2.1,∃j,ltP A j i ∧ PatMatch A P G K env p (lineAt A P la lc j)

theorem native_rule_row_sound (G:ArenaTables A)(va vc K a c la lc i:A.α)
    (hh:ArenaHist A P G va vc K a c)(hrow:NativeRuleRow A P G K la lc i)
    (prev:∀j,ltP A j i→LineTrue A P a c la lc j):LineTrue A P a c la lc i:=by
  obtain ⟨r,hr,env,hc,hp⟩:=hrow
  unfold LineTrue
  apply all_native_rules_sound A P G va vc K a c _ env hh r hr hc
  intro p hp'
  obtain ⟨j,hj,hm⟩:=hp p hp'
  exact ⟨_,hm,prev j hj⟩

-- Free k,N,a,c,la,lc. PA-induction invariant that every earlier line
-- has value 1 under the actual arena valuation, no history assumption.
def linePrefixD : DFormula :=
  .imp (dle (.var 0) (.var 1))
    (dallBelow (.var 0) (.ex (dand
      (dbeta (.var 6) (.var 7) (.var 1) (.var 0))
      (dbeta (.var 4) (.var 5) (.succ (.var 0)) (.succ .zero)))))

def lineEnv (N a c la lc:A.α):A.Env
  | 0=>N | 1=>a | 2=>c | 3=>la | _=>lc

theorem linePrefix_eval (N a c la lc k:A.α):
    feval E (push k (lineEnv A N a c la lc)) linePrefixD ↔
      (leP A k N→∀i,ltP A i k→LineTrue A P a c la lc i):=by
  unfold linePrefixD
  change (feval E _ (dle _ _)→feval E _ (dallBelow _ _))↔_
  rw [Arithmetic.dle_eval E H,Arithmetic.dallBelow_eval E H]
  constructor
  · intro h hk i hi
    obtain ⟨j,hj⟩:=h hk i hi
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H] at hj
    unfold LineTrue lineAt
    rw [nodeBool_true]
    have hidx:j=beta E la lc i:=hj.1
    have ht:oneA A=beta E a c (A.succ j):=hj.2
    rw [←hidx]
    exact ht.symm
  · intro h hk i hi
    refine ⟨lineAt A P la lc i,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H]
    exact ⟨rfl,((nodeBool_true A P _ _ _).mp (h hk i hi)).symm⟩


theorem all_line_truth (N a c la lc:A.α)
    (localSound:∀i,ltP A i N→(∀j,ltP A j i→LineTrue A P a c la lc j)→
       LineTrue A P a c la lc i):∀i,ltP A i N→LineTrue A P a c la lc i:=by
  let ρ:=lineEnv A N a c la lc
  have hb:feval E (push A.zero ρ) linePrefixD:=
    (linePrefix_eval A P N a c la lc _).mpr
      (fun _ i hi=>False.elim (not_lt_zero A C0 i hi))
  have hs(k:A.α)(hk:feval E (push k ρ) linePrefixD):
     feval E (push (A.succ k) ρ) linePrefixD:=by
    apply (linePrefix_eval A P N a c la lc _).mpr
    intro hle i hi
    have hlt:= (succ_le_lt A C0 _ _).mp hle
    have prev:∀j,ltP A j k→LineTrue A P a c la lc j:=
      (linePrefix_eval A P N a c la lc _).mp hk (lt_le A _ _ hlt)
    rcases (lt_succ_cases A C0 _ _).mp hi with h|rfl
    · exact prev i h
    · exact localSound i hlt prev
  exact (linePrefix_eval A P N a c la lc _).mp (I linePrefixD ρ hb hs N)
    (ATG.PAResearch.L2525.le_refl A C0 N)

def NativeExtensionRow (G:ArenaTables A)(T:GateTables A)(K base count la lc i:A.α):Prop :=
  ∃ k z l r,ltP A k count ∧
    PatMatch A P G K (extEnv A z l r) extPat (lineAt A P la lc i) ∧
    VarMatch A P G K z (A.succ (A.add base k)) ∧
    SignedMatch A P G K l (idxL A P T k) (signL A P T k) ∧
    SignedMatch A P G K r (idxR A P T k) (signR A P T k)

-- No local soundness axiom in the assembled result: every row must
-- satisfy either the actual finite-schema matching relation or the exact
-- extension-axiom matching relation. Actual decoder transport remains separate.
theorem actual_paid_line_truth
    (G:ArenaTables A)(T:GateTables A)(va vc K a c base oldA oldC count la lc N:A.α)
    (hh:ArenaHist A P G va vc K a c)
    (hT:GateOK A P T base count)
    (ht:GateHist A P T base oldA oldC count va vc)
    (old:∀j,leP A j base→beta E oldA oldC j=A.zero∨beta E oldA oldC j=oneA A)
    (rows:∀i,ltP A i N→NativeRuleRow A P G K la lc i∨
      NativeExtensionRow A P G T K base count la lc i):
    ∀i,ltP A i N→LineTrue A P a c la lc i:=by
  apply all_line_truth A P N a c la lc
  intro i hi prev
  rcases rows i hi with hr|he
  · exact native_rule_row_sound A P G va vc K a c la lc i hh hr prev
  · obtain ⟨k,z,l,r,hk,hc,hz,hl,hr⟩:=he
    exact native_extension_line_sound A P G T va vc K a c base oldA oldC count k _ z l r
      hh hT ht old hk hc hz hl hr

#print axioms native_extension_line_sound
#print axioms native_rule_row_sound
#print axioms linePrefix_eval
#print axioms all_line_truth
#print axioms actual_paid_line_truth

-- All decoded proof lines are true for every original assignment, after
-- extending it and evaluating the full native arena. The final line is
-- the negation of the supplied root node, hence the root is false.
theorem decoded_terminal_false
    (G:ArenaTables A)(T:GateTables A)(K base oldA oldC count la lc N terminal root:A.α)
    (hG:ArenaOK A P G K)(hT:GateOK A P T base count)
    (old:∀j,leP A j base→beta E oldA oldC j=A.zero∨beta E oldA oldC j=oneA A)
    (rows:∀i,ltP A i N→NativeRuleRow A P G K la lc i∨
      NativeExtensionRow A P G T K base count la lc i)
    (hterm:ltP A terminal N)
    (hneg:PatMatch A P G K (fun _=>root) (.neg (.slot 0)) (lineAt A P la lc terminal)):
    ∃ va vc a c,GateHist A P T base oldA oldC count va vc ∧
      ArenaHist A P G va vc K a c ∧
      (∀i,ltP A i N→LineTrue A P a c la lc i) ∧ nodeBool A P a c root=false := by
  obtain ⟨va,vc,ht⟩:=gate_valuation_completion A P T base oldA oldC count hT
  obtain ⟨a,c,hh⟩:=arena_valuation_completion A P G va vc K hG
  have hl:=actual_paid_line_truth A P G T va vc K a c base oldA oldC count la lc N hh hT ht old rows
  refine ⟨va,vc,a,c,ht,hh,hl,?_⟩
  have h:=hl terminal hterm
  unfold LineTrue at h
  rw [match_truth A P G va vc K a c _ hh hneg] at h
  simpa [pval] using h

#print axioms decoded_terminal_false
end ATG.PAResearch.R2585
