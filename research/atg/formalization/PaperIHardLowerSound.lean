import PaperIHardLowerStandard

/-! Actual legal hard machine failure matrix implies a genuine marked
positive formula and supplied failing history at the literal fixed clock. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.PaperII ATG.PaperII.RawParser
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open PaperI.PrefixVerifier PaperI.OrdinaryVerifier PaperI.OrdinaryPointwise
noncomputable section
set_option maxHeartbeats 1000000

theorem hardLowerRecord_sound (L : Layout) (H : Fits L) (q b n T l m d : Nat)
    (Z F O Y a : Bits)
    (h : Eval listModel (lowerNums listModel q b n T l m)
      (lowerStrs listModel (marked L) Z F O Y a) (hardLowerRecord d)) :
    q=L.q ∧ b=width L.q ∧
    ∃ f w : Bits,F=mark f ∧ a=mark w ∧ n=f.length ∧ T=(f.length+2)^d ∧
      verify (mark f) (mark w)=true ∧
      checkPackedTrace .search (marked L) (mark f) T Z=true ∧ failedAt L f T := by
  have h' : (T=(n+2)^d) ∧
    Eval listModel (lowerNums listModel q b n T l m) (lowerStrs listModel (marked L) Z F O Y a) verifyingPair ∧
    Eval listModel (dynamicEnv q b n T) (traceStrings (marked L) Z F) (validNativeTraceFormula .search) ∧
    Eval listModel (lowerNums listModel q b n T l m) (lowerStrs listModel (marked L) Z F O Y a) outputRecord ∧
    ¬Eval listModel (lowerNums listModel q b n T l m) (lowerStrs listModel (marked L) Z F O Y a) outputSuccessful := by
    simp only [hardLowerRecord,Eval,eval_subBound] at h
    have hn : subNEnv listModel (lowerNums listModel q b n T l m) (lowerStrs listModel (marked L) Z F O Y a)
        (fun i=>.var (min i 3))=dynamicEnv q b n T := by
      funext i
      by_cases hi:i<3
      · interval_cases i <;> rfl
      · simp only [subNEnv,evalTerm]
        rw [Nat.min_eq_right (by omega : (3 : Nat) ≤ i)]
        simp [lowerNums,dynamicEnv,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
    have hs : subSEnv listModel (lowerStrs listModel (marked L) Z F O Y a) (fun i=>min i 2)=
        traceStrings (marked L) Z F := by
      funext i
      by_cases hi:i<2
      · interval_cases i <;> rfl
      · simp [subSEnv,lowerStrs,traceStrings,Nat.min_eq_right (by omega : (2 : Nat) ≤ i),show i ≠ 0 by omega,show i ≠ 1 by omega]
    rw [hn,hs] at h
    refine ⟨?_,h.2⟩
    have hh := h.1
    change T=evalTerm listModel (lowerNums listModel q b n T l m) (lowerStrs listModel (marked L) Z F O Y a) (clockE d dynN 0) at hh
    rw [clockE_eval] at hh
    exact hh
  obtain ⟨hT,hpair,htrace,hout,hfail⟩:=h'
  have hs := (static_rebase .search q b n T (marked L) Z F).mp htrace.1
  obtain ⟨C,R,hC,hq,hr,hR⟩:=(staticFormula_exact .search q b (marked L) Z).mp hs
  have hc : C=code L := Option.some.inj (hC.symm.trans (marked_valid L H))
  subst C
  have hq':q=L.q := hq.symm
  subst q
  have hb:=rank_forces_width hR
  subst b
  rw [hq'] at hpair htrace hout hfail
  refine ⟨rfl,rfl,?_⟩
  obtain ⟨hf,hfm,ha,ham,_⟩:=(pairRecord_eval _ _ _ _ _ _ _ _ _ _ _ _).mp hpair.1
  obtain ⟨hF,hfL⟩:=marked_of_length_bit F n hf hfm
  obtain ⟨hA,haL⟩:=marked_of_length_bit a m ha ham
  let f:=F.take n
  let w:=a.take m
  have hF':F=mark f := hF
  have hA':a=mark w := hA
  have hfn:f.length=n := hfL
  have hwm:w.length=m := haL
  have hV : verify (mark f) (mark w)=true := by
    have hp:=hpair.2
    rw [eval_subBound] at hp
    have hN : subNEnv listModel (lowerNums listModel L.q (width L.q) n T l m) (lowerStrs listModel (marked L) Z F O Y a)
      (fun _=>.zero)=fun _=>listModel.zero := rfl
    have hS : subSEnv listModel (lowerStrs listModel (marked L) Z F O Y a) (fun i=>if i=0 then 2 else 5)=rawInputs listModel F a := by
      funext i;by_cases hi:i=0 <;> simp [subSEnv,lowerStrs,rawInputs,hi]
    rw [hN,hS,hF',hA'] at hp
    exact (ordinary_pointwise_marked f w).mp hp
  have hcheck : checkPackedTrace .search (marked L) (mark f) T Z=true := by
    rw [hF',←hfn] at htrace
    exact (valid_native_formula_exact (marked_valid L H)).mp htrace
  refine ⟨f,w,hF',hA',hfn.symm,by rw [hfn];exact hT,hV,hcheck,?_⟩
  have hO:O=mark (runAt L f T T).output := by
    rw [hF',←hfn] at hout
    exact outputRecord_forces L H f Z O Y a T l m hcheck hout
  intro hs
  apply hfail
  constructor
  · change bitAt Z (rowBaseN .search L.q (width L.q) n T T+L.q)
    rw [←hfn]
    exact (supplied_packed_state L H f Z T T L.q hcheck le_rfl (by omega)).mpr hs.1.symm
  · rw [eval_subBound]
    have hn : subNEnv listModel (lowerNums listModel L.q (width L.q) n T l m) (lowerStrs listModel (marked L) Z F O Y a)
      (fun _=>.zero)=fun _=>listModel.zero := rfl
    have hS : subSEnv listModel (lowerStrs listModel (marked L) Z F O Y a) (fun i=>if i=0 then 2 else 3)=rawInputs listModel F O := by
      funext i;by_cases hi:i=0 <;> simp [subSEnv,lowerStrs,rawInputs,hi]
    rw [hn,hS,hF',hO]
    exact (ordinary_pointwise_marked f _).mpr hs.2

#print axioms hardLowerRecord_sound
end
end PaperI.HardNative
