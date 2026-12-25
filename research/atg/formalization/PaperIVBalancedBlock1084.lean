import PaperIVBalancedGateFormula1083

/-! Internal three-copy circuit block compiler. N occupies block zero;
C is copied twice into disjoint blocks one and two. Each input is a
literal four-table source descriptor, padded to a common dimension and
row count; all emitted tables are formed by old bounded comprehension. -/
namespace ATG.PaperIVBalanced1084
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083

def blockArea (r:E) : E := mul (numeral 3) (dim r)
def blockCount (m:E) : E := mul (numeral 3) m
def blockAreaM (M:Model) (r:M.Num) := M.mul (nv M 3) (suc M r)
def blockCountM (M:Model) (m:M.Num) := M.mul (nv M 3) m
def blockPos (m g k:E) : E := add (mul g m) k
def blockPosM (M:Model) (m g k:M.Num) := M.add (M.mul g m) k
def blockWire (r g a:E) : E := blockPos (dim r) g a
def blockWireM (M:Model) (r g a:M.Num) := blockPosM M (suc M r) g a

noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def which {M:Model} (s:SEnv M) (g:M.Num) : SEnv M :=
  fun j=>if g=M.zero then s j else s (j+4)
def sourceBit (r g k a:E) (j:Nat) : P :=
  or (and (eq g zero) (table r k a j)) (and (PaperI.NativeFormula.not (eq g zero)) (table r k a (j+4)))
def sourceTag (g k:E) : P :=
  or (and (eq g zero) (bit k 3)) (and (PaperI.NativeFormula.not (eq g zero)) (bit k 7))
def blockAddress (r m g k a:E) : E :=
  add (mul (blockPos m g k) (blockArea r)) (blockWire r g a)
def blockAddressM (M:Model) (r m g k a:M.Num) :=
  M.add (M.mul (blockPosM M m g k) (blockAreaM M r)) (blockWireM M r g a)

def blockTable (u r m:E) (j:Nat) : P :=
  existsN (numeral 2) fun g=>existsN m fun k=>and (lt k m)
    (existsN r fun a=>and (eq u (blockAddress r m g k a)) (sourceBit r g k a j))
def blockTag (u m:E) : P :=
  existsN (numeral 2) fun g=>existsN m fun k=>and (lt k m)
    (and (eq u (blockPos m g k)) (sourceTag g k))

def BlockTableBit (M:Model) (r m u:M.Num) (j:Nat) (s:SEnv M) : Prop :=
  ∃ g,M.le g (nv M 2) ∧ ∃ k,M.le k m ∧ strict M k m ∧ ∃ a,M.le a r ∧
    u=blockAddressM M r m g k a ∧ tableM M r k a (which s g j)
def BlockTagBit (M:Model) (m u:M.Num) (s:SEnv M) : Prop :=
  ∃ g,M.le g (nv M 2) ∧ ∃ k,M.le k m ∧ strict M k m ∧
    u=blockPosM M m g k ∧ M.bit k (which s g 3)

theorem blockTable_semantics (M:Model) (n:NEnv M) (s:SEnv M) (j:Nat) :
    Eval M n s ((blockTable (free 0) (free 1) (free 2) j) 0) ↔
      BlockTableBit M (n 1) (n 2) (n 0) j s := by
  simp [blockTable,BlockTableBit,sourceBit,which,table,tableM,index,indexM,blockAddress,blockAddressM,
    blockPos,blockPosM,blockWire,blockWireM,blockArea,blockAreaM,dim,strict,existsN,free,bit,eq,le,lt,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,one,zero,succ,numeral,
    Eval,evalTerm,push,evalNatTerm_generic,suc,nv]
  constructor
  · rintro ⟨g,hg,k,hk,hks,a,ha,hu,hh⟩
    refine ⟨g,hg,k,hk,hks,a,ha,hu,?_⟩
    rcases hh with ⟨he,hb⟩|⟨he,hb⟩ <;> simp_all
  · rintro ⟨g,hg,k,hk,hks,a,ha,hu,hh⟩
    refine ⟨g,hg,k,hk,hks,a,ha,hu,?_⟩
    by_cases he:g=M.zero
    · exact Or.inl ⟨he,by simpa [he] using hh⟩
    · exact Or.inr ⟨he,by simpa [he] using hh⟩

theorem blockTag_semantics (M:Model) (n:NEnv M) (s:SEnv M) :
    Eval M n s ((blockTag (free 0) (free 1)) 0) ↔ BlockTagBit M (n 1) (n 0) s := by
  simp [blockTag,BlockTagBit,sourceTag,which,blockPos,blockPosM,strict,existsN,free,bit,eq,le,lt,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,one,zero,succ,numeral,
    Eval,evalTerm,push,evalNatTerm_generic,suc,nv]
  constructor
  · rintro ⟨g,hg,k,hk,hks,hu,hh⟩
    refine ⟨g,hg,k,hk,hks,hu,?_⟩
    rcases hh with ⟨he,hb⟩|⟨he,hb⟩ <;> simp_all
  · rintro ⟨g,hg,k,hk,hks,hu,hh⟩
    refine ⟨g,hg,k,hk,hks,hu,?_⟩
    by_cases he:g=M.zero
    · exact Or.inl ⟨he,by simpa [he] using hh⟩
    · exact Or.inr ⟨he,by simpa [he] using hh⟩

def BlockEmit (M:Model) (r m:M.Num) (s q:SEnv M) : Prop :=
  (∀ j,j<3→∀ u,strict M u (M.mul (blockCountM M m) (blockAreaM M r))→
    (M.bit u (q j) ↔ BlockTableBit M r m u j s)) ∧
  (∀ u,strict M u (blockCountM M m)→(M.bit u (q 3) ↔ BlockTagBit M m u s))

theorem block_tables_exist (M:Model) (HV:Satisfies M V0.Axiom) (r m:M.Num) (s:SEnv M) :
    ∃ q,BlockEmit M r m s q := by
  let n:NEnv M:=fun j=>if j=0 then r else m
  let b:=M.mul (blockCountM M m) (blockAreaM M r)
  have make (j:Nat) : ∃ X:M.Str,∀ u,strict M u b→(M.bit u X ↔ BlockTableBit M r m u j s) := by
    obtain ⟨X,_,h⟩:=comprehension_of_satisfies M HV ((blockTable (free 0) (free 1) (free 2) j) 0) n s b
    exact ⟨X,fun u hu=>(h u hu).trans (blockTable_semantics M (push u n) s j)⟩
  obtain ⟨A,hA⟩:=make 0
  obtain ⟨B,hB⟩:=make 1
  obtain ⟨C,hC⟩:=make 2
  obtain ⟨D,_,hD⟩:=comprehension_of_satisfies M HV ((blockTag (free 0) (free 1)) 0)
    (fun _=>m) s (blockCountM M m)
  refine ⟨fun j=>if j=0 then A else if j=1 then B else if j=2 then C else D,?_,?_⟩
  · intro j hj u hu
    have h : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases h with rfl|rfl|rfl
    · exact hA u hu
    · exact hB u hu
    · exact hC u hu
  · intro u hu
    simp only [show ¬(3:Nat)=0 by decide,show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,if_false]
    exact (hD u hu).trans (blockTag_semantics M (push u (fun _=>m)) s)

theorem block_wire_bound (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M)
    (r g a:M.Num) (hg:M.le g (nv M 2)) (ha:M.le a r) :
    strict M (blockWireM M r g a) (blockAreaM M r) := by
  let F:=basic_facts M HV s
  exact strict_le_trans F HV s _ _ _ (rect_inside_general F HV s g g a (suc M r) (le_refl F _) ((F.B11 _ _).mp ha))
    (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ ((F.B11 _ _).mp hg)))

theorem block_row_bound (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M)
    (m g k:M.Num) (hg:M.le g (nv M 2)) (hk:strict M k m) :
    strict M (blockPosM M m g k) (blockCountM M m) := by
  let F:=basic_facts M HV s
  exact strict_le_trans F HV s _ _ _ (rect_inside_general F HV s g g k m (le_refl F _) hk)
    (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ ((F.B11 _ _).mp hg)))

theorem block_wire_predecessor (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (r:M.Num) :
    ∃ rp,suc M rp=blockAreaM M r := by
  let F:=basic_facts M HV s
  have hb:=block_wire_bound M HV s r M.zero M.zero (F.B9 _) (F.B9 _)
  unfold blockWireM blockPosM at hb
  rw [zero_mul F HV s,F.B3] at hb
  obtain ⟨rp,_,h⟩:=F.B12 _ (Ne.symm hb.2)
  exact ⟨rp,h⟩

theorem block_row_coverage (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M)
    (m k:M.Num) (hk:strict M k (blockCountM M m)) :
    ∃ g,M.le g (nv M 2) ∧ ∃ a,strict M a m ∧ k=blockPosM M m g a := by
  let F:=basic_facts M HV s
  have hm:m≠M.zero := by
    intro he
    unfold blockCountM at hk
    rw [he,mul_comm F HV s,zero_mul F HV s] at hk
    exact hk.2 (F.B7 _ _ hk.1 (F.B9 _))
  obtain ⟨g,hg,a,ha,he⟩:=rectangle_coverage M HV s (nv M 3) m k hm hk
  exact ⟨g,(F.B11 _ _).mpr hg,a,ha,he⟩

end
end ATG.PaperIVBalanced1084
