import PaperIIINativePackedLocal

namespace ATGPaperIIINativeCheckerRule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector ATGPaperIIINativeRuleLookup
open ATGPaperIIINativePlan

/-- Every actual fixed source-table field in the chosen plan satisfies
    the literal native checker rank comparison and action digit read. -/
theorem rule_matches_checker (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (E W : M.Str) (hE : FixedBits M E E0) (hW : RankBits M W C.q)
    (S : Selector M) (P : Plan M)
    (live : strict M S.c (nv M C.q)) (ha : M.le S.insym (nv M 3))
    (h0 : M.le S.d0 (nv M 2)) (h1 : M.le S.d1 (nv M 2))
    (hP : RuleFor M C S P.rule) (hb : RuleBounds M C P.rule) :
    let r := scanRowM M S.c S.insym S.d0 S.d1
    let q := nv M C.q
    let b := nv M (width C.q)
    (∀ j,strict M j b→(M.bit (M.add (codeRowM M q b r) j) E ↔
      M.bit (M.add (M.mul P.rule.dest b) j) W)) ∧
    pairM M E (actionAtM M q b r (nv M 0)) P.rule.w0 ∧
    pairM M E (actionAtM M q b r (nv M 1)) P.rule.w1 ∧
    pairM M E (actionAtM M q b r (nv M 2)) P.rule.inAct ∧
    pairM M E (actionAtM M q b r (nv M 3)) P.rule.mv0 ∧
    pairM M E (actionAtM M q b r (nv M 4)) P.rule.mv1 ∧
    pairM M E (actionAtM M q b r (nv M 5)) P.rule.emit := by
  let BF:=basic_facts M HV s
  obtain ⟨c,hc,hec⟩ := numeral_strict_exhaust BF S.c C.q live
  obtain ⟨a,ha',hea⟩ := numeral_exhaust BF S.insym 3 ha
  obtain ⟨u,hu,heu⟩ := numeral_exhaust BF S.d0 2 h0
  obtain ⟨v,hv,hev⟩ := numeral_exhaust BF S.d1 2 h1
  have hindex : scanRowM M S.c S.insym S.d0 S.d1=nv M (36*c+9*a+3*u+v) := by
    rw [hec,hea,heu,hev,scanRowM_nv M BF]
  have hRule : P.rule=rowOut M (C.rows.getD (36*c+9*a+3*u+v) (defaultRow C.q)) := by
    rcases hP with ⟨_,k,_,hk,he⟩|⟨hfr,_⟩
    · have heK := (numeral_eq BF _ _).mp (hk.symm.trans hindex)
      subst k; exact he
    · exact False.elim (live.2 (BF.B7 _ _ live.1 hfr))
  have H := fixed_rule_full M HV s E0 C hp E W hE hW c a u v hc (by omega) (by omega) (by omega)
  obtain ⟨hd,hw0,hw1,hia,hm0,hm1,hem⟩ := hb
  dsimp only at H ⊢
  rw [hec,hea,heu,hev]
  exact ⟨(H.1 _ hd).mpr (congrArg RuleOut.dest hRule),
    (H.2 0 (by decide) _ hw0).mpr (congrArg RuleOut.w0 hRule),
    (H.2 1 (by decide) _ hw1).mpr (congrArg RuleOut.w1 hRule),
    (H.2 2 (by decide) _ hia).mpr (congrArg RuleOut.inAct hRule),
    (H.2 3 (by decide) _ hm0).mpr (congrArg RuleOut.mv0 hRule),
    (H.2 4 (by decide) _ hm1).mpr (congrArg RuleOut.mv1 hRule),
    (H.2 5 (by decide) _ hem).mpr (congrArg RuleOut.emit hRule)⟩

end ATGPaperIIINativeCheckerRule
#print axioms ATGPaperIIINativeCheckerRule.rule_matches_checker
