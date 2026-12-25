import PaperIVBalancedSlots1082

/-! Exact literal emitted-row equivalence in arbitrary bare V0 models:
old copied rows correspond to the implicit copy verifier, and link
rows correspond to column equalities. Coverage of every target row
is proved by bounded quotient/remainder induction (not postulated). -/
namespace ATG.PaperIVBalanced1082
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1081 PaperIVBalanced1079

theorem slot_one_le_two (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) :
    M.le M.one (nv M 2) := by
  let F:=basic_facts M HV s
  have h:=nv_le F 1 2 (by decide)
  change M.le (M.add M.zero M.one) (nv M 2) at h
  rwa [zero_add F HV s] at h

theorem slot_zero_ne_one (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) :
    M.zero≠M.one := by
  let F:=basic_facts M HV s
  have h:=F.B1 M.zero
  unfold suc at h
  rw [zero_add F HV s] at h
  exact h.symm

theorem slot_two_ne_zero (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) :
    nv M 2≠M.zero := nv_ne (basic_facts M HV s) 2 0 (by decide)

theorem slot_two_ne_one (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) :
    nv M 2≠M.one := by
  let F:=basic_facts M HV s
  have h:=nv_ne F 2 1 (by decide)
  change nv M 2≠M.add M.zero M.one at h
  rwa [zero_add F HV s] at h

theorem source_row_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m rp k : M.Num) (I O W : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) (hk : strict M k m) :
    RowTruth M false rp k O W ↔ RectRowTruth M r k I W := by
  let F:=basic_facts M HV s
  unfold RowTruth RectRowTruth
  rw [source_slot_iff M HV s r m rp k M.zero I O W hD hO hk (F.B9 _),
    source_slot_iff M HV s r m rp k M.one I O W hD hO hk (slot_one_le_two M HV s),
    source_slot_iff M HV s r m rp k (nv M 2) I O W hD hO hk (le_refl F _)]

theorem link_row_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m rp a b : M.Num) (I O W : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) (ha : strict M a m) (hb : M.le b r) :
    ¬RowTruth M false rp (M.add m (rectPosM M r a b)) O W ↔
      (M.bit (rectPosM M r a b) W ↔ M.bit (rectPosM M r (suc M a) b) W) := by
  let F:=basic_facts M HV s
  unfold RowTruth
  rw [link_slot_iff M HV s r m rp a b M.zero I O W hD hO ha hb (F.B9 _),
    link_slot_iff M HV s r m rp a b M.one I O W hD hO ha hb (slot_one_le_two M HV s),
    link_slot_iff M HV s r m rp a b (nv M 2) I O W hD hO ha hb (le_refl F _)]
  have h01 := slot_zero_ne_one M HV s
  have h20 := slot_two_ne_zero M HV s
  have h21 := slot_two_ne_one M HV s
  simp only [true_and,h01,Ne.symm h01,h20,h21,false_and,or_false,false_or,Xor,not_false_eq_true,and_true]
  by_cases hp : M.bit (rectPosM M r a b) W <;>
    by_cases hn : M.bit (rectPosM M r (suc M a) b) W <;> simp_all

theorem emitted_rows_semantics (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m rp : M.Num) (I O W : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) :
    (∀ k,strict M k (outRowsM M r m)→¬RowTruth M false rp k O W) ↔
      RectCoherent M r m W ∧ (∀ k,strict M k m→¬RectRowTruth M r k I W) := by
  constructor
  · intro h
    constructor
    · intro a ha b hb
      exact (link_row_iff M HV s r m rp a b I O W hD hO ha hb).mp
        (h _ (link_row_bound M HV s r m a b ha hb))
    · intro k hk hr
      exact h k (source_row_bound M HV s r m k hk)
        ((source_row_iff M HV s r m rp k I O W hD hO hk).mpr hr)
  · rintro ⟨hc,hrows⟩ k hk
    rcases emitted_row_coverage M HV s r m k hk with hk'|⟨a,ha,b,hb,he⟩
    · intro hr
      exact hrows k hk' ((source_row_iff M HV s r m rp k I O W hD hO hk').mp hr)
    · rw [he]
      exact (link_row_iff M HV s r m rp a b I O W hD hO ha hb).mpr (hc a ha b hb)

theorem actual_emitted_rows_iff (M : Model) (HV : Satisfies M V0.Axiom)
    (r m rp : M.Num) (I O W : M.Str) (hD : suc M rp=rectAreaM M r m)
    (hO : EmittedWord M r m I O) :
    Eval M (fun i=>if i=0 then rp else outRowsM M r m)
      (fun i=>if i=0 then O else W) (rowChecks false) ↔
    Eval M (fun i=>if i=0 then r else m) (fun i=>if i=0 then I else W) rectLinks ∧
    Eval M (fun i=>if i=0 then r else m) (fun i=>if i=0 then I else W) rectRows := by
  rw [rowChecks_semantics,rectLinks_semantics,rectRows_semantics]
  simp only [if_true,if_false,Nat.one_ne_zero]
  constructor
  · intro h
    obtain ⟨hc,hr⟩ := (emitted_rows_semantics M HV (fun _=>I) r m rp I O W hD hO).mp
      (fun k hk=>h k hk.1 hk)
    exact ⟨hc,fun k _ hk=>hr k hk⟩
  · rintro ⟨hc,hr⟩ k hk hks
    exact (emitted_rows_semantics M HV (fun _=>I) r m rp I O W hD hO).mpr
      ⟨hc,fun k h=>hr k h.1 h⟩ k hks

end ATG.PaperIVBalanced1082
