import PaperIIINativeCheckerLive

namespace ATGPaperIIINativeCheckerAccept
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF ATGPaperIIINativeRuleLookup
open ATGPaperIIINativePlan ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover ATGPaperIIINativeFieldExact
open ATGPaperIIINativeCheckerRule ATGPaperIIINativeCheckerLive ATGPaperIIINativeShapePreserve
set_option linter.unusedSimpArgs false

theorem plan_live_sem (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (E W F : M.Str) (hE : FixedBits M E E0) (hRank : RankBits M W C.q)
    (n T i : M.Num) (hi : strict M i T) (S : Selector M) (P : Plan M)
    (hS : Selected M (nv M C.q) n T i F (RowRead M (nv M C.q) (nv M (width C.q)) n T W i) S)
    (hP : PlanFor M C n S P) (hB : PlanBounds M C n i P)
    (hStep : ∀ f,Well M (nv M C.q) n T f→
      (RowRead M (nv M C.q) (nv M (width C.q)) n T W (suc M i) (addr M (nv M C.q) n T f) ↔
      FieldTruth M (nv M C.q) n T S P (RowRead M (nv M C.q) (nv M (width C.q)) n T W i) f))
    (live : strict M S.c (nv M C.q)) :
    LiveSem M (nv M C.q) (nv M (width C.q)) n T i S.c E W F := by
  classical
  let s := strings E W F
  let BF:=basic_facts M HV s
  let q:=nv M C.q
  let b:=nv M (width C.q)
  let old:=RowRead M q b n T W i
  let new:=RowRead M q b n T W (suc M i)
  let r:=scanRowM M S.c S.insym S.d0 S.d1
  obtain ⟨hc,hcB,hh,hhB,h0i,h0T,h0B,h1i,h1T,h1B,hli,hlT,hlB,hSym,ha,hd0,hD0,hd1,hD1⟩ := hS
  obtain ⟨⟨hd,hw0,hw1,hia,hm0,hm1,hem⟩,hh',h0',h1',hl'⟩ := hB
  obtain ⟨hRule,hIn,hMv0,hMv1,hEmit⟩ := hP
  have hd' : M.le P.rule.dest (suc M q) := hd
  have h0T' := le_trans BF HV s _ _ _ h0' (suc_le_of_strict BF _ _ hi)
  have h1T' := le_trans BF HV s _ _ _ h1' (suc_le_of_strict BF _ _ hi)
  have hlT' := le_trans BF HV s _ _ _ hl' (suc_le_of_strict BF _ _ hi)
  obtain ⟨hDest,hW0,hW1,hIA,hM0,hM1,hEM⟩ := rule_matches_checker M HV s C E0 hp E W hE hRank S P live ha hd0 hd1 hRule
    ⟨hd,hw0,hw1,hia,hm0,hm1,hem⟩
  have hNewState := (hStep (.state P.rule.dest) hd').mpr rfl
  have hNewInput := (hStep (.input P.h) hh').mpr rfl
  have hOne := (oneDistinct BF HV s).1
  have hNewHead0 := (hStep (.head M.zero P.h0) ⟨BF.B9 _,h0T'⟩).mpr (by simp [FieldTruth,TapeHead])
  have hNewHead1 := (hStep (.head M.one P.h1) ⟨le_refl BF _,h1T'⟩).mpr (by simp [FieldTruth,TapeHead,hOne])
  have hNewLen := (hStep (.outLen P.l) hlT').mpr rfl
  refine ⟨S.h,hh,hhB,S.insym,ha,hSym,S.d0,hd0,S.d1,hd1,⟨S.h0,h0T,h0B,hD0⟩,⟨S.h1,h1T,h1B,hD1⟩,
    ⟨P.rule.dest,hd',hNewState,hDest⟩,⟨P.rule.inAct,hia,hIA,P.h,hh',hNewInput,hIn⟩,?_,?_⟩
  · intro j hj
    have hOne : M.one≠M.zero := (oneDistinct BF HV s).1
    rcases tape_cases M HV s j hj with rfl|rfl
    · refine ⟨S.h0,h0T,h0B,P.h0,h0T',hNewHead0,P.rule.w0,hw0,hW0,P.rule.mv0,hm0,?_,hMv0,?_⟩
      · change pairM M E (actionAtM M q b r (M.add (nv M 3) M.zero)) P.rule.mv0
        rw [BF.B3]; exact hM0
      · intro x hx
        have H0 := hStep (.cell M.zero x M.zero) ⟨BF.B9 _,hx,BF.B9 _⟩
        have H1 := hStep (.cell M.zero x M.one) ⟨BF.B9 _,hx,le_refl BF _⟩
        constructor
        · intro he
          apply (digit_pair_iff M HV s new _ _ hw0).mpr
          exact ⟨by simpa [addr,BF.B3,FieldTruth,OldHead,Write,CellTruth,he,Ne.symm hOne] using H0,
            by simpa [addr,FieldTruth,OldHead,Write,CellTruth,he,hOne] using H1⟩
        · intro he
          exact ⟨(by simpa [addr,BF.B3,FieldTruth,OldHead,he] using H0 : new (cellCol M q n T M.zero x) ↔ _).symm,
            (by simpa [addr,FieldTruth,OldHead,he] using H1 : new (suc M (cellCol M q n T M.zero x)) ↔ _).symm⟩
    · refine ⟨S.h1,h1T,h1B,P.h1,h1T',hNewHead1,P.rule.w1,hw1,?_,P.rule.mv1,hm1,?_,hMv1,?_⟩
      · rw [← nv_one BF HV s]; exact hW1
      · change pairM M E (actionAtM M q b r (M.add (nv M 3) M.one)) P.rule.mv1
        rw [← nv_one BF HV s,nv_add BF]; exact hM1
      · intro x hx
        have H0 := hStep (.cell M.one x M.zero) ⟨le_refl BF _,hx,BF.B9 _⟩
        have H1 := hStep (.cell M.one x M.one) ⟨le_refl BF _,hx,le_refl BF _⟩
        constructor
        · intro he
          apply (digit_pair_iff M HV s new _ _ hw1).mpr
          exact ⟨by simpa [addr,BF.B3,FieldTruth,OldHead,Write,CellTruth,he,Ne.symm hOne,hOne] using H0,
            by simpa [addr,FieldTruth,OldHead,Write,CellTruth,he,hOne] using H1⟩
        · intro he
          exact ⟨(by simpa [addr,BF.B3,FieldTruth,OldHead,he,hOne] using H0 : new (cellCol M q n T M.one x) ↔ _).symm,
            (by simpa [addr,FieldTruth,OldHead,he,hOne] using H1 : new (suc M (cellCol M q n T M.one x)) ↔ _).symm⟩
  · refine ⟨S.l,hlT,hlB,P.l,hlT',hNewLen,P.rule.emit,hem,hEM,?_,?_⟩
    · rcases hEmit with ⟨he,hl⟩|⟨he,hl⟩
      · exact Or.inl ⟨he,hl⟩
      · have H := hStep (.outBit S.l) hlT
        refine Or.inr ⟨he,hl,?_⟩
        simpa [addr,FieldTruth,strict] using H
    · intro j hj hlt
      have H := hStep (.outBit j) hj
      simpa [addr,FieldTruth,hlt,hlt.2] using H.symm

theorem frozen_all_bits (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (C : Code) (q n T : M.Num) (S : Selector M) (P : Plan M) (Old New : M.Num→Prop)
    (hq : q=nv M C.q) (hfrozen : M.le q S.c)
    (hS : Selected M q n T M.zero (s 0) Old S ∨ ∃ i,Selected M q n T i (s 0) Old S)
    (hs : ∃ i,LocalShape M q n T i Old)
    (hP : PlanFor M C n S P)
    (H : ∀ f,Well M q n T f→(New (addr M q n T f)↔FieldTruth M q n T S P Old f)) :
    ∀ c,strict M c (rowSizeM M q n T)→(Old c↔New c) := by
  let BF:=basic_facts M HV s
  have hSel : ∃ i,Selected M q n T i (s 0) Old S := by rcases hS with h|h; exact ⟨M.zero,h⟩; exact h
  obtain ⟨i,hSel⟩ := hSel
  obtain ⟨j,hShape⟩ := hs
  obtain ⟨hR,hIn,hM0,hM1,hEmit⟩ := hP
  have heR : P.rule=frozenOut M S := by
    rcases hR with ⟨h,_⟩|⟨_,he⟩
    · exact False.elim (h.2 (BF.B7 _ _ h.1 (hq ▸ hfrozen)))
    · exact he
  have heH : P.h=S.h := input_move_unique BF HV s _ _ _ _ _ (by rw [heR]; exact Or.inr (Or.inl ⟨rfl,rfl⟩)) hIn
  have he0 : P.h0=S.h0 := move_unique BF HV s _ _ _ _ (by rw [heR]; exact Or.inr (Or.inl ⟨rfl,rfl⟩)) hM0
  have he1 : P.h1=S.h1 := move_unique BF HV s _ _ _ _ (by rw [heR]; exact Or.inr (Or.inl ⟨rfl,rfl⟩)) hM1
  have hel : P.l=S.l := emit_unique BF HV s _ _ _ _ (by rw [heR]; exact Or.inl ⟨rfl,rfl⟩) hEmit
  obtain ⟨hc,hcB,hh,hhB,h0i,h0T,h0B,h1i,h1T,h1B,hli,hlT,hlB,hSym,ha,hd0,hD0,hd1,hD1⟩ := hSel
  obtain ⟨⟨c,hC⟩,⟨h,hH⟩,hwork,⟨l,hl,hL,hOut⟩⟩ := hShape
  have ec := hot_eq BF HV s _ _ _ _ _ hC hc (by rw [zero_add BF HV s]; exact hcB)
  have eh := hot_eq BF HV s _ _ _ _ _ hH hh hhB
  have el := hot_eq BF HV s _ _ _ _ _ hL hlT hlB
  have hOne := (oneDistinct BF HV s).1
  have hTwo := (oneDistinct BF HV s).2.1
  intro c' hc'
  obtain ⟨f,hf,rfl⟩ := field_cover BF HV s q n T c' hc'
  rw [H f hf]
  cases f with
  | state x=> rw [FieldTruth,heR]; simpa [addr,zero_add BF HV s,frozenOut,ec] using hC.2 x hf
  | input x=> rw [FieldTruth,heH,eh]; exact hH.2 x hf
  | outLen x=> rw [FieldTruth,hel,el]; exact hL.2 x hf
  | head t x=>
    have ht : strict M t (nv M 2) := by have hh:=hf.1; rw [← nv_one BF HV s] at hh; exact (BF.B11 _ _).mp hh
    obtain ⟨⟨v,_,hv⟩,_⟩ := hwork t ht
    rcases tape_cases M HV s t ht with rfl|rfl
    · have e := hot_eq BF HV s _ _ _ _ _ hv h0T (by rw [head_add BF HV s]; exact h0B)
      have h := hv.2 x hf.2; rw [head_add BF HV s] at h
      simpa [addr,FieldTruth,TapeHead,he0,e] using h
    · have e := hot_eq BF HV s _ _ _ _ _ hv h1T (by rw [head_add BF HV s]; exact h1B)
      have h := hv.2 x hf.2; rw [head_add BF HV s] at h
      simpa [addr,FieldTruth,TapeHead,he1,e,hOne] using h
  | cell t x b=>
    have ht : strict M t (nv M 2) := by have hh:=hf.1; rw [← nv_one BF HV s] at hh; exact (BF.B11 _ _).mp hh
    have hb1 := hf.2.2
    rw [← nv_one BF HV s] at hb1
    obtain ⟨k,hk,rfl⟩ := numeral_exhaust BF b 1 hb1
    have hk':k=0∨k=1 := by omega
    rcases tape_cases M HV s t ht with rfl|rfl <;>
      simp [FieldTruth,OldHead,Write,heR,frozenOut,hOne]
    · by_cases he:x=S.h0
      · subst x; simp only [if_true]
        obtain ⟨h0,h1⟩ := (digit_pair_iff M HV s Old _ _ hd0).mp hD0
        rcases hk' with rfl|rfl
        · simpa [addr,BF.B3,CellTruth,Ne.symm hOne,show nv M 0=M.zero from rfl] using h0
        · simpa [addr,CellTruth,nv_one BF HV s,hOne] using h1
      · simp [he]
    · by_cases he:x=S.h1
      · subst x; simp only [if_true]
        obtain ⟨h0,h1⟩ := (digit_pair_iff M HV s Old _ _ hd1).mp hD1
        rcases hk' with rfl|rfl
        · simpa [addr,BF.B3,CellTruth,Ne.symm hOne,show nv M 0=M.zero from rfl] using h0
        · simpa [addr,CellTruth,nv_one BF HV s,hOne] using h1
      · simp [he]
  | outBit x=>
    simp only [FieldTruth,heR,frozenOut,Ne.symm hTwo,and_false,or_false]
    by_cases hlt:strict M x S.l
    · simp [hlt]
    · have hge : M.le S.l x := by
        rcases BF.B10 S.l x with h|h
        · exact h
        · exact Classical.byContradiction (fun he=>hlt ⟨h,fun e=>he (e ▸ le_refl BF _)⟩)
      simp [hlt,addr,hOut x hf (el ▸ hge)]

end ATGPaperIIINativeCheckerAccept
#print axioms ATGPaperIIINativeCheckerAccept.plan_live_sem
#print axioms ATGPaperIIINativeCheckerAccept.frozen_all_bits
