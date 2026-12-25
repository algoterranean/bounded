import PaperIVBalancedRows1082

/-! The actual target coefficient array is a legal three-slot row
system, provided the original literal input is legal. This is exact
well-formedness of the emitted word in arbitrary V0 models. -/
namespace ATG.PaperIVBalanced1082
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1081 PaperIVBalanced1079

def SlotUnique (M : Model) (r m : M.Num) (I : M.Str) : Prop :=
  ∀ k,strict M k m→∀ t,M.le t (nv M 2)→
    ∀ i,M.le i r→∀ j,M.le j r→∀ i',M.le i' r→∀ j',M.le j' r→
      M.bit (coeffM M r k t i j) I ∧ M.bit (coeffM M r k t i' j') I→i=i' ∧ j=j'

theorem inputWF_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s inputWellFormed ↔ SlotUnique M (n 0) (n 1) (s 0) := by
  simp [inputWellFormed,slotWellFormed,coefficient,coeffM,SlotUnique,PaperIVBalanced1079.dim,all,
    free,bit,eq,le,lt,imp,PaperI.NativeFormula.and,add,mul,one,zero,succ,numeral,
    Eval,evalTerm,push,evalNatTerm_generic,strict,suc,nv]

theorem emitted_slot_unique (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m rp : M.Num) (I O : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) (hI : SlotUnique M r m I) :
    SlotUnique M rp (outRowsM M r m) O := by
  intro k hk t ht i hi j hj i' hi' j' hj' hbits
  have h1:=(coefficient_target_iff M HV s r m rp k t i j I O hD hO hk ht hi hj).mp hbits.1
  have h2:=(coefficient_target_iff M HV s r m rp k t i' j' I O hD hO hk ht hi' hj').mp hbits.2
  rcases h1 with h1|h1
  · rcases h2 with h2|h2
    · obtain ⟨hk',a,ha,b,hb,hc,hia,hjb⟩:=h1
      obtain ⟨_,a',ha',b',hb',hc',hia',hjb'⟩:=h2
      obtain ⟨hea,heb⟩:=hI k hk' t ht a ha b hb a' ha' b' hb' ⟨hc,hc'⟩
      exact ⟨by rw [hia,hia',hea],by rw [hjb,hjb',heb]⟩
    · exact False.elim (linkAt_not_source M HV s r m k t i' j' h1.1 h2)
  · rcases h2 with h2|h2
    · exact False.elim (linkAt_not_source M HV s r m k t i j h2.1 h1)
    · obtain ⟨a,ha,b,hb,he,h1⟩:=h1
      obtain ⟨a',ha',b',hb',he',h2⟩:=h2
      obtain ⟨hea,heb⟩:=link_row_injective M HV s r m a a' b b' hb hb' (he.symm.trans he')
      subst a'; subst b'
      rcases h1 with ⟨h1t,h1i,h1j⟩|⟨h1t,h1i,h1j⟩
      all_goals rcases h2 with ⟨h2t,h2i,h2j⟩|⟨h2t,h2i,h2j⟩
      · exact ⟨h1i.trans h2i.symm,(h1j.trans h1i).trans ((h2j.trans h2i).symm)⟩
      · exact False.elim (slot_zero_ne_one M HV s (h1t.symm.trans h2t))
      · exact False.elim (slot_zero_ne_one M HV s (h2t.symm.trans h1t))
      · exact ⟨h1i.trans h2i.symm,(h1j.trans h1i).trans ((h2j.trans h2i).symm)⟩

theorem actual_emitted_inputWF (M : Model) (HV : Satisfies M V0.Axiom)
    (r m rp : M.Num) (I O W : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O)
    (hI : Eval M (fun i=>if i=0 then r else m) (fun i=>if i=0 then I else W) inputWellFormed) :
    Eval M (fun i=>if i=0 then rp else outRowsM M r m) (fun i=>if i=0 then O else W) inputWellFormed := by
  rw [inputWF_semantics] at hI ⊢
  exact emitted_slot_unique M HV (fun _=>I) r m rp I O hD hO hI

end ATG.PaperIVBalanced1082
