import Root2593
namespace ATG.PAResearch.R2593
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585
open ATG.TwoSorted
open PaperI.PrefixVerifier
variable (A:Arithmetic)(P:ModelsPA A)
local notation "M" => actual_PA_words A P

def termScopeB (n s:Nat):NTerm→Bool
  | .var i=>i<n
  | .zero|.one=>true
  | .add a b|.mul a b=>termScopeB n s a && termScopeB n s b
  | .length i=>i<s

def formScopeB (n s:Nat):Formula→Bool
  | .falsum|.truth=>true
  | .eq a b|.le a b=>termScopeB n s a && termScopeB n s b
  | .strEq i j=>(i<s)&&(j<s)
  | .bit a j=>termScopeB n s a && (j<s)
  | .not p=>formScopeB n s p
  | .and p q|.or p q|.implies p q=>formScopeB n s p && formScopeB n s q
  | .allLE t p|.someLE t p=>termScopeB n s t && formScopeB (n+1) s p

theorem termScopeB_exact (n s:Nat)(t:NTerm):termScopeB n s t=true↔termScoped n s t:=by
  induction t <;> simp_all [termScopeB,termScoped]

theorem formScopeB_exact (n s:Nat)(p:Formula):formScopeB n s p=true↔formulaScoped n s p:=by
  induction p generalizing n <;> simp_all [formScopeB,formulaScoped,termScopeB_exact]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem clause_only_raw : formulaScoped 3 1 clauseFormula:=
  (formScopeB_exact 3 1 _).mp (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem literal_only_raw : formulaScoped 6 1 rawLiteralFormula:=
  (formScopeB_exact 6 1 _).mp (by decide)

theorem rawInputs_agree (z w v:A.α):Agree 1 (rawInputs M z w) (rawInputs M z v):=by
  intro i hi
  have he:i=0:=by omega
  subst i
  rfl

theorem clause_assignment_independent (z w v N start len:A.α):
    ClauseRecognized A P z w N start len↔ClauseRecognized A P z v N start len:=by
  exact formula_local clauseFormula clause_only_raw (fun _ _=>rfl) (rawInputs_agree A P z w v)

theorem literal_assignment_independent (z w v N start len i name sign:A.α):
    LiteralRecognized A P z w N start len i name sign↔LiteralRecognized A P z v N start len i name sign:=by
  exact formula_local rawLiteralFormula literal_only_raw (fun _ _=>rfl) (rawInputs_agree A P z w v)

-- The all-assignment fields of a raw clause match follow from one fixed raw
-- recognizer view. Actual source decoder needs only provide syntax at w=0.
def single_clause_binding (G:ArenaTables A)(K z N base node start len count ta tc la lc:A.α)
    (hs:leP A start N)(hl:leP A len N)
    (src:ClauseRecognized A P z A.zero N start len)
    (fold:FoldMatch A P G K count ta tc la lc false)
    (eqnode:node=lineAt A P ta tc count)
    (cover:∀ i name sign,leP A i N→leP A name N→leP A sign (oneA A)→
      LiteralRecognized A P z A.zero N start len i name sign→
      leP A (A.succ name) base∧∃j,ltP A j count∧
        SignedMatch A P G K (lineAt A P la lc j) (A.succ name) sign):
    RawClauseMatch A P G K z N base node :=
  ⟨start,len,count,ta,tc,la,lc,hs,hl,
    (fun w=>(clause_assignment_independent A P z w A.zero N start len).mpr src),
    fold,eqnode,
    fun w i name sg hi hn hsg hr=>cover i name sg hi hn hsg
      ((literal_assignment_independent A P z w A.zero N start len i name sg).mp hr)⟩

#print axioms clause_only_raw
#print axioms literal_only_raw
#print axioms clause_assignment_independent
#print axioms literal_assignment_independent
#print axioms single_clause_binding
end ATG.PAResearch.R2593
