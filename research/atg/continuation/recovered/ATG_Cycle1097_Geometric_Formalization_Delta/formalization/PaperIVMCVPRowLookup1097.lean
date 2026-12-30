import PaperIVMCVPRowEmit1097

namespace ATG.PaperIVMCVPRowLookup1097
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1081 ATG.PaperIVBalanced1082 ATG.PaperIVBalanced1083
open ATG.PaperIVMCVPRowSyntax1097 ATG.PaperIVMCVPRowEmit1097 ATG.PaperIVMCVPGateExtract1096
set_option maxHeartbeats 3000000

def RowsBounded (M:Model)(E G I:M.Str)(g d r m:M.Num):Prop :=
  ∀ k a b c tag,LayerRow M E G I g d k a b c tag→
    strict M k m∧M.le a r∧M.le b r∧M.le c r∧M.le tag M.one
def RowsCover (M:Model)(E G I:M.Str)(g d m:M.Num):Prop :=
  ∀ k,strict M k m→∃ a b c tag,LayerRow M E G I g d k a b c tag
def RowsUnique (M:Model)(E G I:M.Str)(g d:M.Num):Prop :=
  ∀ k a b c tag a' b' c' tag', LayerRow M E G I g d k a b c tag→
    LayerRow M E G I g d k a' b' c' tag'→a'=a∧b'=b∧c'=c∧tag'=tag

theorem coord_le (M:Model)(j:Nat)(a b c r:M.Num)(ha:M.le a r)(hb:M.le b r)(hc:M.le c r):
    M.le (coordM j a b c) r :=by
  unfold coordM
  split <;> try assumption
  split <;> assumption

theorem emitted_cell_lookup (M:Model)(HV:Satisfies M V0.Axiom)(E G I:M.Str)(g d r m:M.Num)(q:SEnv M)
    (he:Emit M E G I g d r m q)(k v:M.Num)(j:Nat)(hk:strict M k m)(hv:M.le v r)(hj:j<3):
    tableM M r k v (q j)↔∃ a,M.le a r∧∃ b,M.le b r∧∃ c,M.le c r∧∃ tag,M.le tag M.one∧
      v=coordM j a b c∧LayerRow M E G I g d k a b c tag :=by
  let F:=basic_facts M HV q
  have hb:strict M (indexM M r k v) (M.mul m (suc M r)):=by
    unfold indexM
    exact strict_le_trans F HV q _ _ _
      (rect_inside_general F HV q k k v (suc M r) (le_refl F _) ((F.B11 _ _).mp hv))
      (mul_mono F HV q _ _ _ (suc_le_of_strict F _ _ hk))
  unfold tableM
  rw [(he.1 j hj).2.2 _ hb]
  constructor
  · rintro ⟨k',hk',a,ha,b,hb,c,hc,tag,ht,heq,hrow⟩
    unfold indexM at heq
    have hv':=coord_le M j a b c r ha hb hc
    obtain ⟨h1,h2⟩:=rect_unique_general F HV q k k' v (coordM j a b c) (suc M r)
      ((F.B11 _ _).mp hv) ((F.B11 _ _).mp hv') heq
    subst k'
    exact ⟨a,ha,b,hb,c,hc,tag,ht,h2,hrow⟩
  · rintro ⟨a,ha,b,hb,c,hc,tag,ht,heq,hrow⟩
    exact ⟨k,hk,a,ha,b,hb,c,hc,tag,ht,congrArg (indexM M r k) heq,hrow⟩

theorem emitted_cell_exact (M:Model)(HV:Satisfies M V0.Axiom)(E G I:M.Str)(g d r m:M.Num)(q:SEnv M)
    (he:Emit M E G I g d r m q)(hB:RowsBounded M E G I g d r m)(hU:RowsUnique M E G I g d)
    (k a b c tag v:M.Num)(hrow:LayerRow M E G I g d k a b c tag)(hv:M.le v r)(j:Nat)(hj:j<3):
    tableM M r k v (q j)↔v=coordM j a b c :=by
  obtain ⟨hk,ha,hb,hc,ht⟩:=hB k a b c tag hrow
  rw [emitted_cell_lookup M HV E G I g d r m q he k v j hk hv hj]
  constructor
  · rintro ⟨a',_,b',_,c',_,tag',_,heq,hrow'⟩
    obtain ⟨h1,h2,h3,_⟩:=hU k a b c tag a' b' c' tag' hrow hrow'
    subst a' b' c'
    exact heq
  · intro hh
    exact ⟨a,ha,b,hb,c,hc,tag,ht,hh,hrow⟩

theorem emitted_tag_exact (M:Model)(E G I:M.Str)(g d r m:M.Num)(q:SEnv M)
    (he:Emit M E G I g d r m q)(hB:RowsBounded M E G I g d r m)(hU:RowsUnique M E G I g d)
    (k a b c tag:M.Num)(hrow:LayerRow M E G I g d k a b c tag):
    M.bit k (q 3)↔tag=M.one :=by
  obtain ⟨hk,ha,hb,hc,ht⟩:=hB k a b c tag hrow
  rw [he.2.2.2 k hk]
  constructor
  · rintro ⟨a',_,b',_,c',_,hr'⟩
    exact (hU k a b c tag a' b' c' M.one hrow hr').2.2.2.symm
  · intro hh
    subst tag
    exact ⟨a,ha,b,hb,c,hc,hrow⟩

theorem relation_rowAt (M:Model)(HV:Satisfies M V0.Axiom)(E G I:M.Str)(g d r m:M.Num)(q:SEnv M)
    (he:Emit M E G I g d r m q)(hB:RowsBounded M E G I g d r m)(hU:RowsUnique M E G I g d)
    (k a b c:M.Num)(mode:Bool)(hrow:LayerRow M E G I g d k a b c (if mode then M.one else M.zero)):
    RowAt M r m q k a b c mode:=by
  let tag:=if mode then M.one else M.zero
  obtain ⟨hk,ha,hb,hc,ht⟩:=hB k a b c tag hrow
  have hA:tableM M r k a (q 0):=(emitted_cell_exact M HV E G I g d r m q he hB hU k a b c tag a hrow ha 0 (by decide)).mpr rfl
  have hB':tableM M r k b (q 1):=(emitted_cell_exact M HV E G I g d r m q he hB hU k a b c tag b hrow hb 1 (by decide)).mpr rfl
  have hC:tableM M r k c (q 2):=(emitted_cell_exact M HV E G I g d r m q he hB hU k a b c tag c hrow hc 2 (by decide)).mpr rfl
  refine ⟨hk,ha,hb,hc,⟨hA,hB',hC⟩,?_⟩
  rw [emitted_tag_exact M E G I g d r m q he hB hU k a b c tag hrow]
  have h01:=slot_zero_ne_one M HV q
  cases mode <;> simp [tag,h01]

theorem emitted_GateWF (M:Model)(HV:Satisfies M V0.Axiom)(E G I:M.Str)(g d r m:M.Num)(q:SEnv M)
    (he:Emit M E G I g d r m q)(hB:RowsBounded M E G I g d r m)(hU:RowsUnique M E G I g d)
    (hCover:RowsCover M E G I g d m):GateWF M r m q:=by
  intro k hk
  obtain ⟨a,b,c,tag,hrow⟩:=hCover k hk
  obtain ⟨_,ha,hb,hc,_⟩:=hB k a b c tag hrow
  refine ⟨a,b,c,ha,hb,hc,?_,?_⟩
  · exact ⟨(emitted_cell_exact M HV E G I g d r m q he hB hU k a b c tag a hrow ha 0 (by decide)).mpr rfl,
      (emitted_cell_exact M HV E G I g d r m q he hB hU k a b c tag b hrow hb 1 (by decide)).mpr rfl,
      (emitted_cell_exact M HV E G I g d r m q he hB hU k a b c tag c hrow hc 2 (by decide)).mpr rfl⟩
  · intro a' b' c' ha' hb' hc' hrow'
    exact ⟨(emitted_cell_exact M HV E G I g d r m q he hB hU k a b c tag a' hrow ha' 0 (by decide)).mp hrow'.1,
      (emitted_cell_exact M HV E G I g d r m q he hB hU k a b c tag b' hrow hb' 1 (by decide)).mp hrow'.2.1,
      (emitted_cell_exact M HV E G I g d r m q he hB hU k a b c tag c' hrow hc' 2 (by decide)).mp hrow'.2.2⟩

#print axioms emitted_cell_lookup
#print axioms emitted_cell_exact
#print axioms emitted_tag_exact
#print axioms relation_rowAt
#print axioms emitted_GateWF
end ATG.PaperIVMCVPRowLookup1097
