import PaperIIINativeDynamicChecker

namespace ATGPaperIIINativeStaticChecker
set_option linter.unusedSimpArgs false
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIINativePackedProject ATGPaperIIINativeDynamicChecker
open ATGPaperIIINativeCheckerLive ATGPaperIIICNBarePow

theorem canonical_rank_bit (M : Model) (W : M.Str) (q : Nat) (H : RankBits M W q)
    (i j : Nat) (hi : i<q+2) (hj : j<width q) :
    M.bit (nv M (i*width q+j)) W ↔ bitAt (rawRank q) (i*width q+j) := by
  rw [H i hi j hj]
  unfold rawRank bitAt
  rw [rankWord_bit (rankRows_ok q) (by omega) hj]
  have he : (rankRows q).getD i []=beBits (width q) i := by
    simp [rankRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]
  rw [he]

theorem rank_accept (M : Model) (HV : Satisfies M V0.Axiom) (q : Nat) (W : M.Str)
    (H : RankBits M W q) (HL : M.le (nv M ((q+2)*width q)) (M.length W)) :
    Eval M (pairEnv (nv M q) (nv M (width q))) (fun _=>W) rankFormula := by
  let b := width q
  let BF := basic_facts M HV (fun _=>W)
  have R := (rankLocal_prefix (rankPrefix_rankWord q)).mpr (rankRows_ok q)
  change RankLocal q b (rawRank q) at R
  obtain ⟨_,hb,hn,ht,hs⟩ := R
  have hB (i j : Nat) (hi : i<q+2) (hj : j<b) :
      M.bit (M.add (M.mul (nv M i) (nv M b)) (nv M j)) W ↔ bitAt (rawRank q) (i*b+j) := by
    rw [nv_mul BF,nv_add BF]
    exact canonical_rank_bit M W q H i j hi hj
  simp only [rankFormula,rankAddr,all,existsN,free,len,le,lt,bit,PaperI.NativeFormula.and,imp,
    PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,Eval,evalTerm,push,pairEnv,Nat.one_ne_zero,
    if_true,if_false,←nv_suc,nv_mul BF,nv_add BF]
  simp only [Nat.reduceAdd,Nat.reduceEqDiff,if_false,←nv_one BF HV (fun _=>W),nv_add BF,nv_mul BF]
  refine ⟨HL,?_,?_,?_,?_⟩
  · exact nv_le BF 1 b hb
  · intro j _ hj
    obtain ⟨k,hk,rfl⟩ := numeral_strict_exhaust BF j b hj
    have H0 := canonical_rank_bit M W q H 0 k (by omega) hk
    exact fun h=>hn k hk (by simpa using H0.mp (by simpa using h))
  · have H0 := canonical_rank_bit M W q H (q+1) 0 (by omega) hb
    rw [BF.B3]
    simpa only [Nat.add_zero] using H0.mpr (by simpa using ht)
  · intro i _ hi
    obtain ⟨I,hI,rfl⟩ := numeral_strict_exhaust BF i (q+1) hi
    obtain ⟨p,hp,h0,h1,hpre,hpost⟩:=hs I hI
    refine ⟨nv M p,nv_le BF p b (by omega),nv_strict BF p b hp,?_,?_,?_,?_⟩
    · simp only [nv_mul BF,nv_add BF]
      rw [canonical_rank_bit M W q H I p (by omega) hp];exact h0
    · simp only [nv_mul BF,nv_add BF]
      rw [canonical_rank_bit M W q H (I+1) p (by omega) hp];exact h1
    · intro j _ hj
      obtain ⟨J,hJ,rfl⟩:=numeral_strict_exhaust BF j p hj
      have hJb : J<b := by omega
      simp only [nv_mul BF,nv_add BF]
      rw [canonical_rank_bit M W q H I J (by omega) hJb,canonical_rank_bit M W q H (I+1) J (by omega) hJb]
      exact ⟨(hpre J hJ).mp,(hpre J hJ).mpr⟩
    · intro j _ hj
      obtain ⟨J,hJ,rfl⟩:=numeral_strict_exhaust BF j b hj.2
      have hpJ : p<J := by
        have hl := (numeral_le BF p J).mp hj.1.1
        have hn : p≠J := fun h=>hj.1.2 (congrArg (nv M) h)
        omega
      simp only [nv_mul BF,nv_add BF]
      rw [canonical_rank_bit M W q H I J (by omega) hJ,canonical_rank_bit M W q H (I+1) J (by omega) hJ]
      exact hpost J hpJ hJ

theorem full_code_accept (M : Model) (HV : Satisfies M V0.Axiom) (C : Code)
    (E0 : Bits) (hp : parseMarked .search E0=some C) (E W F : M.Str)
    (hE : FixedBits M E E0) (hLen : M.length E=nv M E0.length)
    (H : RankBits M W C.q) (n T : M.Num) :
    Eval M (env (nv M C.q) (nv M (width C.q)) n T) (strings E W F) (fullCodeFormula .search) := by
  let q:=C.q
  let b:=width q
  let BF:=basic_facts M HV (fun _=>E)
  have S : FullCodeLocal .search q b E0 (rawRank q) :=
    (fullCodeFormula_semantics .search q b E0 (rawRank q)).mp
      ((fullCodeFormula_parser (rankPrefix_rankWord q) (rankRows_ok q)).mpr ⟨C,hp,rfl⟩)
  obtain ⟨hq,hl,hm,hpre,hzero,hdest,hact⟩:=S
  simp only [fullCodeFormula,rankAddr,all,existsN,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,imp,
    PaperI.NativeFormula.not,iff,add,mul,one,succ,numeral,Eval,evalTerm,push,env,strings,
    if_true,if_false,Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    evalNatTerm_generic,numValue_nv,←nv_one BF HV (fun _=>E),nv_add BF,nv_mul BF,
    Nat.reduceAdd,Nat.reduceEqDiff]
  refine ⟨nv_le BF 1 q (by omega),?_,?_,?_,?_,?_,?_⟩
  · rw [hLen,hl]
  · exact (hE _).mpr hm
  · intro j _ hj
    obtain ⟨J,hJ,rfl⟩:=numeral_strict_exhaust BF j q hj
    exact (hE J).mpr (hpre J hJ)
  · exact fun h=>hzero ((hE _).mp h)
  · intro r _ hr
    obtain ⟨R,hR,rfl⟩:=numeral_strict_exhaust BF r (q*scans .search) hr
    obtain ⟨z,hz,hj⟩:=hdest R hR
    refine ⟨nv M z,nv_le BF z _ hz,?_⟩
    intro j _ hJ
    obtain ⟨J,hJs,rfl⟩:=numeral_strict_exhaust BF j b hJ
    simp only [nv_add BF,nv_mul BF]
    rw [hE,canonical_rank_bit M W q H z J (by omega) hJs]
    exact ⟨(hj J hJs).mp,(hj J hJs).mpr⟩
  · intro r _ hr
    obtain ⟨R,hR,rfl⟩:=numeral_strict_exhaust BF r (q*scans .search) hr
    intro j _ hJ
    obtain ⟨J,hJs,rfl⟩:=numeral_strict_exhaust BF j (fields .search) hJ
    simp only [nv_add BF,nv_mul BF,hE]
    rw [hE,hE]
    exact hact R hR J hJs

theorem static_accept (M : Model) (HV : Satisfies M V0.Axiom) (C : Code)
    (E0 : Bits) (hp : parseMarked .search E0=some C) (E W F : M.Str)
    (hE : FixedBits M E E0) (hLen : M.length E=nv M E0.length)
    (H : RankBits M W C.q) (HL : M.le (nv M ((C.q+2)*width C.q)) (M.length W)) (n T : M.Num) :
    Eval M (env (nv M C.q) (nv M (width C.q)) n T) (strings E W F) (staticFormula .search) := by
  simp only [staticFormula,Eval,renameSformula_eval]
  refine ⟨?_,full_code_accept M HV C E0 hp E W F hE hLen H n T⟩
  have hR := rank_accept M HV C.q W H HL
  apply (formula_local rankFormula rankFormula_scoped ?_ ?_).mpr hR
  · intro i hi
    have hh : i=0∨i=1 := by omega
    rcases hh with rfl|rfl <;> rfl
  · intro i hi
    rfl

/-- For every separately fixed legal marked search code, literal TV0 MCVP
    supplies an actual witness of the original complete native checker, with no
    trace hypothesis or extra universal truths. -/
theorem TV0_native_valid (M : Model) (HV : Satisfies M V0.Axiom) (hTV : Satisfies M TV0Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (E F : M.Str) (hE : FixedBits M E E0) (hLen : M.length E=nv M E0.length)
    (n T : M.Num) (hFlen : M.length F=suc M n) (hFmark : M.bit n F) :
    ∃ W,Eval M (env (nv M C.q) (nv M (width C.q)) n T) (strings E W F) (validNativeTraceFormula .search) := by
  obtain ⟨W,hR,hL,hD⟩ := TV0_native_dynamic M HV hTV C E0 hp E F hE n T hFlen hFmark
  exact ⟨W,static_accept M HV C E0 hp E W F hE hLen hR hL n T,hD⟩

end ATGPaperIIINativeStaticChecker
#print axioms ATGPaperIIINativeStaticChecker.canonical_rank_bit
#print axioms ATGPaperIIINativeStaticChecker.rank_accept
#print axioms ATGPaperIIINativeStaticChecker.full_code_accept
#print axioms ATGPaperIIINativeStaticChecker.static_accept
#print axioms ATGPaperIIINativeStaticChecker.TV0_native_valid
