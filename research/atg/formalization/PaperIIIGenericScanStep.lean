import PaperIIIGenericScanRows
import PaperIIIModNative

namespace ATGPaperIIIGenericScanStep
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof PaperI.DynamicProof
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanRows ATGPaperIIIModNative

def FixedBits (M : Model) (E : M.Str) (L : Bits) : Prop :=
  ∀ j, M.bit (nv M j) E ↔ bitAt L j
def RankBits (M : Model) (W : M.Str) (q : Nat) : Prop :=
  ∀ i<q+2,∀ j<width q,M.bit (nv M (i*width q+j)) W ↔ bitAt (beBits (width q) i) j

theorem rankPrefix_rankWord (q : Nat) :
    rankPrefix q (width q) (rankWord q (width q) (rankRows q))=some (rankRows q) := by
  unfold rankPrefix rankWord
  let C := listCodec (bitsCodec (width q)) (q+2)
  have hgood := rankWord_good (rankRows_ok q)
  have hlen : (C.encode (rankRows q)).length=(q+2)*width q := by
    rw [C.encode_size _ hgood]; simp [C,listCodec_size,bitsCodec]
  change C.decode ((C.encode (rankRows q)).take ((q+2)*width q))=some (rankRows q)
  rw [← hlen,List.take_length]
  exact (C.exact_decode _ _).mpr ⟨hgood,rfl⟩

theorem scanRowM_nv (M : Model) (F : BasicFacts M) (c a u v : Nat) :
    scanRowM M (nv M c) (nv M a) (nv M u) (nv M v)=nv M (36*c+9*a+3*u+v) := by
  unfold scanRowM
  simp only [nv_mul F,nv_add F]
  congr 1
  omega

theorem codeRowM_nv (M : Model) (F : BasicFacts M) (q b r : Nat) :
    codeRowM M (nv M q) (nv M b) (nv M r)=nv M (codeRowN .search q b r) := by
  unfold codeRowM codeRowN
  rw [← nv_suc,nv_add F,nv_mul F,nv_add F]
  rfl

theorem actionM_nv (M : Model) (F : BasicFacts M) (q b r : Nat) :
    actionM M (nv M q) (nv M b) (nv M r)=nv M (actionN .search q b r 2) := by
  unfold actionM actionN
  rw [codeRowM_nv M F,nv_mul F,nv_add F,nv_add F]

theorem model_next_dest (M : Model) (BF : BasicFacts M) (m : Nat) (hm : 0<m)
    (E W : M.Str) (hE : FixedBits M E (markedCode m)) (hW : RankBits M W (mq m))
    (r c : Nat) (hr : r<(modRows m).length) (hc : c≤mq m+1)
    (H : ∀ j,strict M j (nv M (width (mq m)))→
      (M.bit (M.add (codeRowM M (nv M (mq m)) (nv M (width (mq m))) (nv M r)) j) E ↔
       M.bit (M.add (M.mul (nv M c) (nv M (width (mq m)))) j) W)) :
    c=((modRows m).getD r (defaultRow (mq m))).dest := by
  apply (parsed_dest_bits (modCode_valid m hm) hr (rankRows_ok (mq m)) (rankPrefix_rankWord (mq m)) hc).mp
  intro j hj
  have hh := H (nv M j) (nv_strict BF _ _ hj)
  rw [codeRowM_nv M BF,nv_add BF,nv_mul BF,nv_add BF,hE,hW c (by omega) j hj] at hh
  have hR := rankWord_bit (rankRows_ok (mq m)) hc hj
  have he : (rankRows (mq m)).getD c []=beBits (width (mq m)) c := by
    simp [rankRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (show c<mq m+2 by omega)]
  rw [he] at hR
  unfold bitAt at hh ⊢
  change (markedCode m).getD (codeRowN .search (mq m) (width (mq m)) r+j) false=true ↔
    (rankWord (mq m) (width (mq m)) (rankRows (mq m))).getD (c*width (mq m)+j) false=true
  rw [hR]
  exact hh

theorem model_next_input_act (M : Model) (BF : BasicFacts M) (HV : Satisfies M V0.Axiom)
    (s : SEnv M) (m : Nat) (hm : 0<m) (E : M.Str) (hE : FixedBits M E (markedCode m))
    (r a : Nat) (hr : r<(modRows m).length)
    (H : pairM M E (actionM M (nv M (mq m)) (nv M (width (mq m))) (nv M r)) (nv M a)) :
    a=((modRows m).getD r (defaultRow (mq m))).actions.getD 2 0 := by
  apply (parsed_action_pair (modCode_valid m hm) hr (show 2<fields .search by decide)).mp
  unfold pairM at H
  rw [actionM_nv M BF,← nv_suc,hE,hE,← nv_one BF HV s] at H -- normalize below
  rcases H with ⟨he,h0,h1⟩|⟨he,h0,h1⟩|⟨he,h0,h1⟩
  · exact Or.inl ⟨(numeral_eq BF a 0).mp he,h0,h1⟩
  · exact Or.inr (Or.inl ⟨(numeral_eq BF a 1).mp he,h0,h1⟩)
  · exact Or.inr (Or.inr ⟨(numeral_eq BF a 2).mp he,h0,h1⟩)

theorem symbol_left (M : Model) (BF : BasicFacts M) (n : M.Num) (F : M.Str) (a : M.Num)
    (H : symbolM M n F M.zero a) : a=M.zero := by
  rcases H with ⟨_,h⟩|⟨he,_⟩|⟨j,_,_,he,_⟩
  · exact h
  · exact False.elim (BF.B1 n he.symm)
  · exact False.elim (BF.B1 j he.symm)

theorem symbol_data (M : Model) (BF : BasicFacts M) (n j : M.Num) (F : M.Str) (a : M.Num)
    (hj : strict M j n) (H : symbolM M n F (suc M j) a) :
    (¬M.bit j F ∧ a=M.one) ∨ (M.bit j F ∧ a=nv M 2) := by
  rcases H with ⟨he,_⟩|⟨he,_⟩|⟨z,_,_,he,h⟩
  · exact False.elim (BF.B1 j he)
  · exact False.elim (hj.2 (BF.B2 _ _ he))
  · have hje := BF.B2 _ _ he
    subst z; exact h

theorem input_act_right (M : Model) (BF : BasicFacts M) (HV : Satisfies M V0.Axiom)
    (s : SEnv M) (old new lim : M.Num) (h : strict M old lim)
    (H : inputMoveM M old new (nv M 2) lim) : new=suc M old := by
  rcases H with ⟨he,_⟩|⟨he,_⟩|⟨_,⟨he,_⟩|⟨_,he⟩⟩
  · exact False.elim (nv_ne BF 2 0 (by decide) he)
  · rw [← nv_one BF HV s] at he
    exact False.elim (nv_ne BF 2 1 (by decide) he)
  · exact False.elim (h.2 he)
  · exact he

theorem live_step_fixed (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat) (hm : 0<m)
    (n T i h : M.Num) (E W F : M.Str)
    (hE : FixedBits M E (markedCode m)) (hW : RankBits M W (mq m))
    (V : RowsView M (nv M (mq m)) (nv M (width (mq m))) n T E W F)
    (hi : strict M i T) (c : Nat) (hc : c<mq m)
    (hcbit : stateAt M (nv M (mq m)) (nv M (width (mq m))) n T W i (nv M c))
    (hhbit : inputAt M (nv M (mq m)) (nv M (width (mq m))) n T W i h)
    (hh : strict M h (suc M n)) (a : Nat) (ha : a<3)
    (hsym : ∀ a',symbolM M n F h a'→a'=nv M a) :
    stateAt M (nv M (mq m)) (nv M (width (mq m))) n T W (suc M i)
      (nv M (scanRow m c a 0 0).dest) ∧
    inputAt M (nv M (mq m)) (nv M (width (mq m))) n T W (suc M i) (suc M h) := by
  let BF := basic_facts M HV (strings E W F)
  obtain ⟨h',hh',hhbit',a',ha',hsym',u,hu,v,hv,c',hc',hcbit',hcode,act,hact,hpair,hnext,hnb,hnb',hmv⟩ :=
    V.live i hi (nv M c) (nv_strict BF _ _ hc) hcbit
  obtain ⟨Hh,Hhb,Hhot⟩ := V.inputHot i hi.1
  have he : h'=h := ((Hhot h' hh').mp hhbit').trans ((Hhot h hh.1).mp hhbit).symm
  subst h'
  have hea := hsym a' hsym'
  subst a'
  obtain ⟨U,hU,rfl⟩ := numeral_exhaust BF u 2 hu
  obtain ⟨V',hV,rfl⟩ := numeral_exhaust BF v 2 hv
  have hc' : M.le c' (nv M (mq m+1)) := hc'
  obtain ⟨C,hC,rfl⟩ := numeral_exhaust BF c' (mq m+1) hc'
  obtain ⟨A,hA,rfl⟩ := numeral_exhaust BF act 2 hact
  rw [scanRowM_nv M BF] at hcode hpair
  let r := 36*c+9*a+3*U+V'
  have hr : r<(modRows m).length := by rw [modRows_length,search_scans]; dsimp [r]; omega
  have heC := model_next_dest M BF m hm E W hE hW r C hr hC hcode
  have heA := model_next_input_act M BF HV (strings E W F) m hm E hE r A hr hpair
  have hrow := modRow_idx m c a U V' hc (by omega) (by omega) (by omega)
  rw [hrow] at heC heA
  have hdest : (scanRow m c a U V').dest=(scanRow m c a 0 0).dest := by
    by_cases h0:a=0 <;> by_cases h3:a=3 <;> simp [scanRow,h0,h3]
  have hact' : (scanRow m c a U V').actions.getD 2 0=2 := by
    have hne : ¬a=3 := by omega
    by_cases h0:a=0 <;> simp [scanRow,h0,hne]
  rw [hdest] at heC
  rw [heC] at hcbit'
  rw [hact'] at heA
  rw [heA] at hmv
  have hn := input_act_right M BF HV (strings E W F) h hnext (suc M n) hh hmv
  rw [hn] at hnb'
  exact ⟨hcbit',hnb'⟩

end ATGPaperIIIGenericScanStep
#print axioms ATGPaperIIIGenericScanStep.rankPrefix_rankWord
#print axioms ATGPaperIIIGenericScanStep.scanRowM_nv
#print axioms ATGPaperIIIGenericScanStep.codeRowM_nv
#print axioms ATGPaperIIIGenericScanStep.actionM_nv
#print axioms ATGPaperIIIGenericScanStep.model_next_dest
#print axioms ATGPaperIIIGenericScanStep.model_next_input_act
#print axioms ATGPaperIIIGenericScanStep.symbol_left
#print axioms ATGPaperIIIGenericScanStep.symbol_data
#print axioms ATGPaperIIIGenericScanStep.input_act_right
#print axioms ATGPaperIIIGenericScanStep.live_step_fixed
