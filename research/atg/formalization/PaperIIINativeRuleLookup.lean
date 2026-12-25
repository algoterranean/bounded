import PaperIIIGenericScanHost

namespace ATGPaperIIINativeRuleLookup
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep

def actionAtM (M : Model) (q b r j : M.Num) :=
  M.add (codeRowM M q b r) (M.add b (M.mul (nv M 2) j))

theorem actionAtM_nv (M : Model) (F : BasicFacts M) (q b r j : Nat) :
    actionAtM M (nv M q) (nv M b) (nv M r) (nv M j)=nv M (actionN .search q b r j) := by
  unfold actionAtM actionN
  rw [codeRowM_nv M F,nv_mul F,nv_add F,nv_add F]

/-- Exact original rank-bit comparison in the generic physical checker,
    for every separately fixed legal search machine, not just a MOD scanner. -/
theorem fixed_dest_iff (M : Model) (BF : BasicFacts M)
    (E0 : Bits) (C : Code) (hp : parseMarked .search E0=some C)
    (E W : M.Str) (hE : FixedBits M E E0) (hW : RankBits M W C.q)
    (r c : Nat) (hr : r<C.rows.length) (hc : c≤C.q+1) :
    (∀ j,strict M j (nv M (width C.q))→
      (M.bit (M.add (codeRowM M (nv M C.q) (nv M (width C.q)) (nv M r)) j) E ↔
       M.bit (M.add (M.mul (nv M c) (nv M (width C.q))) j) W)) ↔
      c=(C.rows.getD r (defaultRow C.q)).dest := by
  rw [← parsed_dest_bits hp hr (rankRows_ok C.q) (rankPrefix_rankWord C.q) hc]
  have hAt (j : Nat) (hj : j<width C.q) :
      (M.bit (M.add (codeRowM M (nv M C.q) (nv M (width C.q)) (nv M r)) (nv M j)) E ↔
       M.bit (M.add (M.mul (nv M c) (nv M (width C.q))) (nv M j)) W) ↔
      (bitAt E0 (codeRowN .search C.q (width C.q) r+j) ↔
        bitAt (rankWord C.q (width C.q) (rankRows C.q)) (c*width C.q+j)) := by
    rw [codeRowM_nv M BF,nv_add BF,nv_mul BF,nv_add BF,hE,hW c (by omega) j hj]
    have hR := rankWord_bit (rankRows_ok C.q) hc hj
    have he : (rankRows C.q).getD c []=beBits (width C.q) c := by
      simp [rankRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (show c<C.q+2 by omega)]
    unfold bitAt
    rw [hR,he]
  constructor
  · intro H j hj
    exact (hAt j hj).mp (H _ (nv_strict BF j _ hj))
  · intro H j hj
    obtain ⟨k,hk,rfl⟩ := numeral_strict_exhaust BF j _ hj
    exact (hAt k hk).mpr (H k hk)

theorem fixed_action_iff (M : Model) (BF : BasicFacts M) (HV : Satisfies M V0.Axiom)
    (s : SEnv M) (E0 : Bits) (C : Code) (hp : parseMarked .search E0=some C)
    (E : M.Str) (hE : FixedBits M E E0) (r j a : Nat) (hr : r<C.rows.length) (hj : j<fields .search) :
    pairM M E (actionAtM M (nv M C.q) (nv M (width C.q)) (nv M r) (nv M j)) (nv M a) ↔
      a=(C.rows.getD r (defaultRow C.q)).actions.getD j 0 := by
  rw [← parsed_action_pair hp hr hj]
  unfold pairM
  rw [actionAtM_nv M BF,← nv_suc,hE,hE,← nv_one BF HV s]
  change (nv M a=nv M 0 ∧ _ ∨ _) ↔ _
  simp only [numeral_eq BF]
  rfl

theorem fixed_rule_legal (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (c a u v : Nat) (hc : c<C.q) (ha : a<4) (hu : u<3) (hv : v<3) :
    let r:=36*c+9*a+3*u+v
    let row := C.rows.getD r (defaultRow C.q)
    r<C.rows.length ∧ row.dest≤C.q+1 ∧
      ∀ j<6,row.actions.getD j 0<3 := by
  have HP := parseMarked_rows hp
  have hr : 36*c+9*a+3*u+v<C.rows.length := by rw [HP.1,search_scans]; omega
  have hmem : C.rows.getD (36*c+9*a+3*u+v) (defaultRow C.q)∈C.rows := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hr]
    exact List.getElem_mem _
  obtain ⟨hD,hL,hA⟩ := HP.2 _ hmem
  refine ⟨hr,hD,?_⟩
  intro j hj
  have hJ : j<(C.rows.getD (36*c+9*a+3*u+v) (defaultRow C.q)).actions.length := by rw [hL]; exact hj
  apply hA
  let row := C.rows.getD (36*c+9*a+3*u+v) (defaultRow C.q)
  change row.actions.getD j 0 ∈ row.actions
  have hj' : j<row.actions.length := hJ
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj']
  exact List.getElem_mem _

/-- All standard fields of a legal fixed code row are correctly available
    from the actual generic checker bit relations, in any V0 number model. -/
theorem fixed_rule_full (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (E0 : Bits) (C : Code) (hp : parseMarked .search E0=some C)
    (E W : M.Str) (hE : FixedBits M E E0) (hW : RankBits M W C.q)
    (c a u v : Nat) (hc : c<C.q) (ha : a<4) (hu : u<3) (hv : v<3) :
    let r := scanRowM M (nv M c) (nv M a) (nv M u) (nv M v)
    let row := C.rows.getD (36*c+9*a+3*u+v) (defaultRow C.q)
    (∀ d,M.le d (nv M (C.q+1))→
      ((∀ j,strict M j (nv M (width C.q))→
        (M.bit (M.add (codeRowM M (nv M C.q) (nv M (width C.q)) r) j) E ↔
         M.bit (M.add (M.mul d (nv M (width C.q))) j) W)) ↔ d=nv M row.dest)) ∧
    (∀ j<6,∀ a',M.le a' (nv M 2)→
      (pairM M E (actionAtM M (nv M C.q) (nv M (width C.q)) r (nv M j)) a' ↔
       a'=nv M (row.actions.getD j 0))) := by
  let BF:=basic_facts M HV s
  obtain ⟨hr,hd,hact⟩ := fixed_rule_legal C E0 hp c a u v hc ha hu hv
  simp only
  rw [scanRowM_nv M BF]
  constructor
  · intro d hd'
    obtain ⟨D,hD,rfl⟩ := numeral_exhaust BF d _ hd'
    rw [fixed_dest_iff M BF E0 C hp E W hE hW _ _ hr hD,numeral_eq BF]
  · intro j hj a' ha'
    obtain ⟨A,hA,rfl⟩ := numeral_exhaust BF a' _ ha'
    rw [fixed_action_iff M BF HV s E0 C hp E hE _ _ _ hr hj,numeral_eq BF]

end ATGPaperIIINativeRuleLookup
#print axioms ATGPaperIIINativeRuleLookup.actionAtM_nv
#print axioms ATGPaperIIINativeRuleLookup.fixed_dest_iff
#print axioms ATGPaperIIINativeRuleLookup.fixed_action_iff
#print axioms ATGPaperIIINativeRuleLookup.fixed_rule_legal
#print axioms ATGPaperIIINativeRuleLookup.fixed_rule_full
