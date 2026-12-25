import PaperIVBalancedBlockExtract1084

/-! Internal dimension and row padding. Old coordinates remain at their
original indices, while added rows are tautological AND(0,0)=0.
This operation is genuinely supplied by bounded comprehension. -/
namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def padCell (r m k a : E) (j:Nat) : P :=
  or (and (lt k m) (and (le a r) (table r k a j)))
    (and (le m k) (eq a zero))
def padTable (u r m R L:E) (j:Nat):P :=
  existsN L fun k=>and (lt k L) (existsN R fun a=>
    and (eq u (index R k a)) (padCell r m k a j))
def padTag (u m:E):P := or (le m u) (and (lt u m) (bit u 3))
def PadCell (M:Model) (r m k a:M.Num)(j:Nat)(s:SEnv M):Prop :=
  (strict M k m ∧ M.le a r ∧ tableM M r k a (s j))∨(M.le m k ∧ a=M.zero)
def PadTableBit (M:Model)(r m R L u:M.Num)(j:Nat)(s:SEnv M):Prop :=
  ∃ k,strict M k L ∧ ∃ a,M.le a R ∧ u=indexM M R k a ∧ PadCell M r m k a j s
def PadEmit (M:Model)(r m R L:M.Num)(s q:SEnv M):Prop :=
  (∀ j,j<3→∀ u,strict M u (M.mul L (suc M R))→
    (M.bit u (q j) ↔ PadTableBit M r m R L u j s)) ∧
  (∀ u,strict M u L→(M.bit u (q 3) ↔ M.le m u ∨ strict M u m ∧ M.bit u (s 3)))

theorem padTable_semantics (M:Model)(n:NEnv M)(s:SEnv M)(j:Nat):
    Eval M n s ((padTable (free 0) (free 1) (free 2) (free 3) (free 4) j) 0) ↔
      PadTableBit M (n 1) (n 2) (n 3) (n 4) (n 0) j s :=by
  simp [padTable,PadTableBit,padCell,PadCell,table,tableM,index,indexM,dim,strict,all,existsN,
    free,bit,eq,le,lt,zero,PaperI.NativeFormula.and,PaperI.NativeFormula.or,add,mul,one,succ,
    Eval,evalTerm,push,evalNatTerm_generic,suc,←and_assoc]

theorem padTag_semantics (M:Model)(n:NEnv M)(s:SEnv M):
    Eval M n s ((padTag (free 0) (free 1)) 0) ↔
      M.le (n 1) (n 0) ∨ strict M (n 0) (n 1) ∧ M.bit (n 0) (s 3) :=by
  simp [padTag,strict,free,bit,eq,le,lt,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    Eval,evalTerm,push,evalNatTerm_generic]

theorem pad_tables_exist (M:Model)(HV:Satisfies M V0.Axiom)(r m R L:M.Num)(s:SEnv M):
    ∃ q,PadEmit M r m R L s q :=by
  let n:NEnv M:=fun j=>if j=0 then r else if j=1 then m else if j=2 then R else L
  let b:=M.mul L (suc M R)
  have make (j:Nat):∃ X:M.Str,∀ u,strict M u b→(M.bit u X ↔ PadTableBit M r m R L u j s):=by
    obtain ⟨X,_,h⟩:=comprehension_of_satisfies M HV
      ((padTable (free 0) (free 1) (free 2) (free 3) (free 4) j) 0) n s b
    exact ⟨X,fun u hu=>(h u hu).trans (padTable_semantics M (push u n) s j)⟩
  obtain ⟨A,hA⟩:=make 0
  obtain ⟨B,hB⟩:=make 1
  obtain ⟨C,hC⟩:=make 2
  obtain ⟨D,_,hD⟩:=comprehension_of_satisfies M HV ((padTag (free 0) (free 1)) 0) (fun _=>m) s L
  refine ⟨fun j=>if j=0 then A else if j=1 then B else if j=2 then C else D,?_,?_⟩
  · intro j hj u hu
    have he:j=0∨j=1∨j=2:=by omega
    rcases he with rfl|rfl|rfl
    · exact hA u hu
    · exact hB u hu
    · exact hC u hu
  · intro u hu
    exact (hD u hu).trans (padTag_semantics M (push u (fun _=>m)) s)

theorem pad_table_exact (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L k a:M.Num)(j:Nat)(he:PadEmit M r m R L s q)
    (hk:strict M k L)(ha:M.le a R)(hj:j<3):
    tableM M R k a (q j) ↔ PadCell M r m k a j s :=by
  let F:=basic_facts M HV s
  have hb:strict M (indexM M R k a) (M.mul L (suc M R)):=by
    unfold indexM
    exact strict_le_trans F HV s _ _ _
      (rect_inside_general F HV s k k a (suc M R) (le_refl F _) ((F.B11 _ _).mp ha))
      (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hk))
  unfold tableM
  rw [he.1 j hj _ hb]
  constructor
  · rintro ⟨k',hk',a',ha',hidx,hc⟩
    unfold indexM at hidx
    obtain ⟨rfl,rfl⟩:=rect_unique_general F HV s k k' a a' (suc M R)
      ((F.B11 _ _).mp ha) ((F.B11 _ _).mp ha') hidx
    exact hc
  · intro h
    exact ⟨k,hk,a,ha,rfl,h⟩

theorem pad_old_cell (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L k a:M.Num)(j:Nat)(he:PadEmit M r m R L s q)
    (hk:strict M k L)(ho:strict M k m)(ha:M.le a R)(hj:j<3) :
    tableM M R k a (q j) ↔ M.le a r ∧ tableM M r k a (s j) :=by
  let F:=basic_facts M HV s
  have hm:¬M.le m k:=fun h=>ho.2 (F.B7 _ _ ho.1 h)
  rw [pad_table_exact M HV s q r m R L k a j he hk ha hj]
  simp [PadCell,ho,hm]

theorem pad_new_cell (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L k a:M.Num)(j:Nat)(he:PadEmit M r m R L s q)
    (hk:strict M k L)(hn:M.le m k)(ha:M.le a R)(hj:j<3) :
    tableM M R k a (q j) ↔ a=M.zero :=by
  let F:=basic_facts M HV s
  have ho:¬strict M k m:=fun h=>h.2 (F.B7 _ _ h.1 hn)
  rw [pad_table_exact M HV s q r m R L k a j he hk ha hj]
  simp [PadCell,ho,hn]

theorem pad_old_tag (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L k:M.Num)(he:PadEmit M r m R L s q)
    (hk:strict M k L)(ho:strict M k m):
    M.bit k (q 3) ↔ M.bit k (s 3) :=by
  let F:=basic_facts M HV s
  have hn:¬M.le m k:=fun h=>ho.2 (F.B7 _ _ ho.1 h)
  rw [he.2 k hk]
  simp [hn,ho]

theorem pad_new_tag (M:Model)(s q:SEnv M)
    (r m R L k:M.Num)(he:PadEmit M r m R L s q)
    (hk:strict M k L)(hn:M.le m k):
    M.bit k (q 3):=(he.2 k hk).mpr (Or.inl hn)

#print axioms pad_tables_exist
#print axioms pad_table_exact
end ATG.PaperIVBalanced1085
