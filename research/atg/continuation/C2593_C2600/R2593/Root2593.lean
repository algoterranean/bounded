import Assignment2593
namespace ATG.PAResearch.R2593
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573
open ATG.PAResearch.R2577 ATG.PAResearch.R2585
open ATG.TwoSorted
open PaperI.PrefixVerifier PaperI.PrefixReverse ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open Arithmetic (beta)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "M" => actual_PA_words A P

-- Explicit syntactic raw→decoded clause binding. A one-way cover suffices:
-- every raw literal recognized in this clause appears as a matched signed
-- literal node in its actual OR fold. Duplicate collapse and reordering allowed.
structure RawClauseMatch (G:ArenaTables A)(K z N base node:A.α) where
  start : A.α
  len : A.α
  count : A.α
  ta : A.α
  tc : A.α
  la : A.α
  lc : A.α
  startBound : leP A start N
  lenBound : leP A len N
  sourceClause : ∀w,ClauseRecognized A P z w N start len
  fold : FoldMatch A P G K count ta tc la lc false
  nodeEq : node=lineAt A P ta tc count
  occurrence : ∀ w i name sign,leP A i N→leP A name N→leP A sign (oneA A)→
    LiteralRecognized A P z w N start len i name sign→
    leP A (A.succ name) base ∧
    ∃j,ltP A j count ∧ SignedMatch A P G K (lineAt A P la lc j) (A.succ name) sign

structure RawRootMatch (G:ArenaTables A)(K z base root:A.α) where
  rawCount : A.α
  lengthEq : (M).length z=suc M ((M).mul (nv M 3) rawCount)
  count : A.α
  ta : A.α
  tc : A.α
  la : A.α
  lc : A.α
  rootEq : root=lineAt A P ta tc count
  fold : FoldMatch A P G K count ta tc la lc true
  clauses : ∀j,ltP A j count→RawClauseMatch A P G K z rawCount base (lineAt A P la lc j)
  empty : (M).length z=oneA A→count=A.zero

include P in
theorem raw_sign_bool (s:A.α)(hs:leP A s (oneA A)):s=A.zero∨s=oneA A:=by
  rcases (le_succ_cases A C0 s A.zero).mp hs with h|h
  · exact Or.inl (le_antisymm A C0 _ _ h (zero_le A C0 _))
  · exact Or.inr h

theorem matched_raw_clause_true (G:ArenaTables A)(T:GateTables A)
    (w z rawN base oldA oldC gateCount va vc K a c node:A.α)
    (old:OldAssignment A P w base oldA oldC)
    (ht:GateHist A P T base oldA oldC gateCount va vc)
    (hh:ArenaHist A P G va vc K a c)
    (source:∀start len,leP A start rawN→leP A len rawN→ClauseRecognized A P z w rawN start len→
      ∃i name sign,leP A i rawN∧leP A name rawN∧leP A sign (oneA A)∧
        LiteralRecognized A P z w rawN start len i name sign∧((M).bit name w↔sign=oneA A))
    (hcl:RawClauseMatch A P G K z rawN base node):
    nodeBool A P a c node=true := by
  obtain ⟨i,name,sign,hi,hn,hs,hl,hbit⟩:=
    source hcl.start hcl.len hcl.startBound hcl.lenBound (hcl.sourceClause w)
  obtain ⟨hb,j,hj,hm⟩:=hcl.occurrence w i name sign hi hn hs hl
  have htrue:LineTrue A P a c hcl.la hcl.lc j:=
    (extended_raw_literal_truth A P G T w base oldA oldC gateCount va vc K a c
      _ name sign old ht hh hb (raw_sign_bool A P sign hs) hm).mpr hbit
  rw [hcl.nodeEq]
  exact (actual_fold_meaning A P G va vc K a c hcl.count hcl.ta hcl.tc hcl.la hcl.lc false hh hcl.fold).mpr
    ⟨j,hj,htrue⟩

theorem raw_root_true (G:ArenaTables A)(T:GateTables A)
    (w z base oldA oldC gateCount va vc K a c root:A.α)
    (old:OldAssignment A P w base oldA oldC)
    (ht:GateHist A P T base oldA oldC gateCount va vc)
    (hh:ArenaHist A P G va vc K a c)
    (hroot:RawRootMatch A P G K z base root)
    (hv:Check A P rawCheckD (rawEnv A z w)):
    nodeBool A P a c root=true := by
  by_cases he:(M).length z=oneA A
  · rw [hroot.rootEq,hroot.empty he]
    exact fold_base A P G va vc K a c hroot.count hroot.ta hroot.tc hroot.la hroot.lc true hh hroot.fold
  · have src:=accepted_exact_raw_clauses A P z w hroot.rawCount he hroot.lengthEq hv
    rw [hroot.rootEq]
    apply (actual_fold_meaning A P G va vc K a c hroot.count hroot.ta hroot.tc hroot.la hroot.lc true hh hroot.fold).mpr
    intro i hi
    exact matched_raw_clause_true A P G T w z hroot.rawCount base oldA oldC gateCount va vc K a c _
      old ht hh src (hroot.clauses i hi)

-- Full historical raw verifier soundness for explicitly source-bound decoded
-- records. No semantic premise concerning truth or UNSAT is supplied.
theorem decoded_historical_raw_unsat (G:ArenaTables A)(T:GateTables A)
    (z K base gateCount la lc N terminal root:A.α)
    (hG:ArenaOK A P G K)(hT:GateOK A P T base gateCount)
    (rows:∀i,ltP A i N→NativeRuleRow A P G K la lc i∨
      NativeExtensionRow A P G T K base gateCount la lc i)
    (hterm:ltP A terminal N)
    (hneg:PatMatch A P G K (fun _=>root) (.neg (.slot 0)) (lineAt A P la lc terminal))
    (hroot:RawRootMatch A P G K z base root):
    ∀w,¬Check A P rawCheckD (rawEnv A z w) := by
  intro w hw
  obtain ⟨oldA,oldC,old⟩:=actual_old_assignment A P w base
  obtain ⟨va,vc,a,c,ht,hh,_,hfalse⟩:=
    decoded_terminal_false A P G T K base oldA oldC gateCount la lc N terminal root
      hG hT old.1 rows hterm hneg
  have htrue:=raw_root_true A P G T w z base oldA oldC gateCount va vc K a c root old ht hh hroot hw
  rw [hfalse] at htrue
  contradiction

theorem decoded_historical_not_sat (G:ArenaTables A)(T:GateTables A)
    (z K base gateCount la lc N terminal root:A.α)
    (hG:ArenaOK A P G K)(hT:GateOK A P T base gateCount)
    (rows:∀i,ltP A i N→NativeRuleRow A P G K la lc i∨
      NativeExtensionRow A P G T K base gateCount la lc i)
    (hterm:ltP A terminal N)
    (hneg:PatMatch A P G K (fun _=>root) (.neg (.slot 0)) (lineAt A P la lc terminal))
    (hroot:RawRootMatch A P G K z base root):
    ¬NumericSat A P z := by
  rintro ⟨w,hw⟩
  exact decoded_historical_raw_unsat A P G T z K base gateCount la lc N terminal root
      hG hT rows hterm hneg hroot w hw

#print axioms matched_raw_clause_true
#print axioms raw_root_true
#print axioms decoded_historical_raw_unsat
#print axioms decoded_historical_not_sat
end ATG.PAResearch.R2593
