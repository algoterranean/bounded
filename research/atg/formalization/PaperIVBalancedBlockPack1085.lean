import PaperIVBalancedSpare1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P

def valuationEnv {M:Model}(V0 V1 V2:M.Str):SEnv M :=
  fun j=>if j=0 then V0 else if j=1 then V1 else V2
def whichVal {M:Model}(s:SEnv M)(g:M.Num):M.Str :=
  if g=M.zero then s 0 else if g=M.one then s 1 else s 2

def selectVal (g a:E):P :=
  or (and (eq g zero) (bit a 0))
    (or (and (eq g one) (bit a 1))
      (and (eq g (numeral 2)) (bit a 2)))
def packBlockBit (u r:E):P :=
  or (eq u (blockArea r))
    (existsN (numeral 2) fun g=>existsN r fun a=>
      and (eq u (blockWire r g a)) (selectVal g a))

theorem packBlock_semantics (M:Model)(HV:Satisfies M V0.Axiom)(n:NEnv M)(s:SEnv M):
    Eval M n s ((packBlockBit (free 0) (free 1)) 0) ↔
    n 0=blockAreaM M (n 1) ∨
      ∃ g,M.le g (nv M 2) ∧ ∃ a,M.le a (n 1) ∧ n 0=blockWireM M (n 1) g a ∧
        M.bit a (whichVal s g) :=by
  simp only [packBlockBit,selectVal,blockArea,blockAreaM,blockWire,blockWireM,blockPos,blockPosM,
    existsN,dim,free,eq,le,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,add,mul,one,zero,succ,numeral,
    Eval,evalTerm,push,evalNatTerm_generic,suc,nv]
  -- The final disjunction is actual model 0,1,2, not a meta-level selector.
  let F:=basic_facts M HV s
  have h12:=slot_two_ne_zero M HV s
  have h21:=slot_two_ne_one M HV s
  have h01:=slot_zero_ne_one M HV s
  have h1:nv M 1=M.one:=zero_add F HV s _
  have h20':numValue M 2≠M.zero:=h12
  have h21':numValue M 2≠M.one:=h21
  have exhaust (g:M.Num)(hg:M.le g (nv M 2)):g=M.zero∨g=M.one∨g=nv M 2:=by
    obtain ⟨i,hi,he⟩:=numeral_exhaust F g 2 hg
    have hh:i=0∨i=1∨i=2:=by omega
    rcases hh with rfl|rfl|rfl
    · exact Or.inl he
    · exact Or.inr (Or.inl (he.trans h1))
    · exact Or.inr (Or.inr he)
  -- convert the explicit disjunction by exhausting the bounded 3 choices
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨g,hg,a,ha,he,hv⟩
    refine ⟨g,hg,a,ha,he,?_⟩
    rcases hv with ⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩
    · simp [whichVal,hb]
    · simpa [whichVal,Ne.symm h01] using hb
    · simpa [whichVal,h12,h21,h20',h21'] using hb
  · rintro ⟨g,hg,a,ha,he,hv⟩
    refine ⟨g,hg,a,ha,he,?_⟩
    obtain h0|h1'|h2:=exhaust g hg
    · subst g; exact Or.inl ⟨rfl,by simpa [whichVal] using hv⟩
    · subst g; exact Or.inr (Or.inl ⟨rfl,by simpa [whichVal,Ne.symm h01] using hv⟩)
    · subst g; exact Or.inr (Or.inr ⟨rfl,by simpa [whichVal,h12,h21,h20',h21'] using hv⟩)

theorem pack_block_exists (M:Model)(HV:Satisfies M V0.Axiom)(r rp:M.Num)
    (vals:SEnv M)(hD:suc M rp=blockAreaM M r)
    (hz:M.bit M.zero (vals 0)):
    ∃ W,VLayout M rp W ∧ ∀ g,M.le g (nv M 2)→∀ a,M.le a r→
      (M.bit (blockWireM M r g a) W ↔ M.bit a (whichVal vals g)) :=by
  let F:=basic_facts M HV vals
  let n:NEnv M:=fun _=>r
  let A:=blockAreaM M r
  let b:=suc M A
  obtain ⟨W,hW,h⟩:=comprehension_of_satisfies M HV ((packBlockBit (free 0) (free 1)) 0) n vals b
  have hh (u:M.Num)(hu:strict M u b):
      M.bit u W ↔ u=A ∨ ∃ g,M.le g (nv M 2) ∧ ∃ a,M.le a r ∧
        u=blockWireM M r g a ∧ M.bit a (whichVal vals g):=
    (h u hu).trans (packBlock_semantics M HV (push u n) vals)
  have hmark:M.bit A W:=(hh _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  have heq (g:M.Num)(hg:M.le g (nv M 2))(a:M.Num)(ha:M.le a r):
      M.bit (blockWireM M r g a) W ↔ M.bit a (whichVal vals g) :=by
    have hlt:=block_wire_bound M HV vals r g a hg ha
    rw [hh _ (strict_le_trans F HV vals _ _ _ hlt (le_suc F _ _ (le_refl F _)))]
    constructor
    · rintro (he|⟨g',hg',a',ha',he,hbit⟩)
      · exact False.elim (hlt.2 he)
      · unfold blockWireM blockPosM at he
        obtain ⟨rfl,rfl⟩:=rect_unique_general F HV vals g g' a a' (suc M r)
          ((F.B11 _ _).mp ha) ((F.B11 _ _).mp ha') he
        exact hbit
    · intro hb
      exact Or.inr ⟨g,hg,a,ha,rfl,hb⟩
  have hz':M.bit (blockWireM M r M.zero M.zero) W:=
    (heq _ (F.B9 _) _ (F.B9 _)).mpr (by simpa [whichVal] using hz)
  unfold blockWireM blockPosM at hz'
  rw [zero_mul F HV vals,F.B3] at hz'
  refine ⟨W,?_,heq⟩
  unfold VLayout
  rw [hD]
  exact ⟨hW,hmark,hz'⟩

theorem pack_block_gate_witness (M:Model)(HV:Satisfies M V0.Axiom)
    (r m rp:M.Num)(s vals:SEnv M)(hD:suc M rp=blockAreaM M r)
    (hW:∀ g,M.le g (nv M 2)→GateWitness M r m (which s g) (whichVal vals g)):
    ∃ W,BlockWitness M r m rp s W ∧ ∀ g,M.le g (nv M 2)→∀ a,M.le a r→
      (M.bit (blockWireM M r g a) W ↔ M.bit a (whichVal vals g)) :=by
  let F:=basic_facts M HV s
  have hz:M.bit M.zero (vals 0):=by simpa [whichVal] using (hW M.zero (F.B9 _)).1.2.2
  obtain ⟨W,hl,hb⟩:=pack_block_exists M HV r rp vals hD hz
  refine ⟨W,⟨hl,?_⟩,hb⟩
  intro g hg k hk a b c ha hb' hc htr
  have hs:=(hW g hg).2 k hk a b c ha hb' hc htr
  unfold BlockGate GateSem at *
  rw [hb g hg a ha,hb g hg b hb',hb g hg c hc]
  exact hs

#print axioms pack_block_exists
#print axioms pack_block_gate_witness
end
end ATG.PaperIVBalanced1085
