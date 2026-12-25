import PaperIHardStandardReadback

namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.PaperII ATG.PaperII.RawParser PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open PaperI.PrefixVerifier PaperI.OrdinaryVerifier PaperI.OrdinaryPointwise PaperI.PrefixStandard PaperI.VirtualWordSyntax
open PaperI.InvalidSearchTrace
noncomputable section
set_option maxHeartbeats 2000000

theorem legalLowerRecord_failure (E : Bits) (C0 : Code) (hp0:parseMarked .search E=some C0) (q b n T l m d : Nat)
    (Z F O Y a : Bits)
    (h : Eval listModel (lowerNums listModel q b n T l m)
      (lowerStrs listModel E Z F O Y a) (hardLowerRecord d)) : FixedFailureAt d C0 := by
  have h' : (T=(n+2)^d) ∧
    Eval listModel (lowerNums listModel q b n T l m) (lowerStrs listModel E Z F O Y a) verifyingPair ∧
    Eval listModel (dynamicEnv q b n T) (traceStrings E Z F) (validNativeTraceFormula .search) ∧
    Eval listModel (lowerNums listModel q b n T l m) (lowerStrs listModel E Z F O Y a) outputRecord ∧
    ¬Eval listModel (lowerNums listModel q b n T l m) (lowerStrs listModel E Z F O Y a) outputSuccessful := by
    simp only [hardLowerRecord,Eval,eval_subBound] at h
    have hn : subNEnv listModel (lowerNums listModel q b n T l m) (lowerStrs listModel E Z F O Y a)
        (fun i=>.var (min i 3))=dynamicEnv q b n T := by
      funext i
      by_cases hi:i<3
      · interval_cases i <;> rfl
      · simp only [subNEnv,evalTerm]
        rw [Nat.min_eq_right (by omega : (3 : Nat) ≤ i)]
        simp [lowerNums,dynamicEnv,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
    have hs : subSEnv listModel (lowerStrs listModel E Z F O Y a) (fun i=>min i 2)=
        traceStrings E Z F := by
      funext i
      by_cases hi:i<2
      · interval_cases i <;> rfl
      · simp [subSEnv,lowerStrs,traceStrings,Nat.min_eq_right (by omega : (2 : Nat) ≤ i),show i ≠ 0 by omega,show i ≠ 1 by omega]
    rw [hn,hs] at h
    refine ⟨?_,h.2⟩
    have hh := h.1
    change T=evalTerm listModel (lowerNums listModel q b n T l m) (lowerStrs listModel E Z F O Y a) (clockE d dynN 0) at hh
    rw [clockE_eval] at hh
    exact hh
  obtain ⟨hT,hpair,htrace,hout,hfail⟩:=h'
  have hs := (static_rebase .search q b n T E Z F).mp htrace.1
  obtain ⟨C,R,hC,hq,hr,hR⟩:=(staticFormula_exact .search q b E Z).mp hs
  have hc : C=C0 := Option.some.inj (hC.symm.trans hp0)
  subst C
  have hq':q=C0.q := hq.symm
  subst q
  have hb:=rank_forces_width hR
  subst b
  rw [hq'] at hpair htrace hout hfail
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
    have hN : subNEnv listModel (lowerNums listModel C0.q (width C0.q) n T l m) (lowerStrs listModel E Z F O Y a)
      (fun _=>.zero)=fun _=>listModel.zero := rfl
    have hS : subSEnv listModel (lowerStrs listModel E Z F O Y a) (fun i=>if i=0 then 2 else 5)=rawInputs listModel F a := by
      funext i;by_cases hi:i=0 <;> simp [subSEnv,lowerStrs,rawInputs,hi]
    rw [hN,hS,hF',hA'] at hp
    exact (ordinary_pointwise_marked f w).mp hp
  have hcheck : checkPackedTrace .search E (mark f) T Z=true := by
    rw [hF',←hfn] at htrace
    exact (valid_native_formula_exact hp0).mp htrace
  have hm' : n=f.length := hfn.symm
  have hT' : T=(f.length+2)^d := by rw [hfn];exact hT
  obtain ⟨cs,hcs,hL,hS,hlen,hbit⟩ := supplied_general_final E f Z C0 T hp0 hcheck
  let c:=cs.getD T (initial .search (some C0) T)
  have hO:O=mark c.output := by
    rw [hF',←hfn] at hout
    exact outputRecord_general_forces E f Z O Y a C0 T l m c.output hL hlen hbit hout
  have hf : ¬(c.state=C0.q ∧ verify (mark f) (mark c.output)=true) := by
    intro hs
    apply hfail
    constructor
    · change bitAt Z (rowBaseN .search C0.q (width C0.q) n T T+C0.q)
      rw [←hfn]
      exact hS.mpr hs.1
    · rw [eval_subBound]
      have hn : subNEnv listModel (lowerNums listModel C0.q (width C0.q) n T l m) (lowerStrs listModel E Z F O Y a)
        (fun _=>.zero)=fun _=>listModel.zero := rfl
      have hS' : subSEnv listModel (lowerStrs listModel E Z F O Y a) (fun i=>if i=0 then 2 else 3)=rawInputs listModel F O := by
        funext i;by_cases hi:i=0 <;> simp [subSEnv,lowerStrs,rawInputs,hi]
      rw [hn,hS',hF',hO]
      exact (ordinary_pointwise_marked f _).mpr hs.2
  refine ⟨f,w,cs,hV,hT' ▸ hcs,?_⟩
  unfold fixedClockSuccess
  dsimp only
  rw [←hT']
  exact hf

theorem original_lower_implies_failure (d : Nat) (ν : NEnv stdCanonical) (s : SEnv stdCanonical)
    (hf:Holds stdCanonical ν s (OriginalLower d)) : NativeFixedFailure d := by
  intro E C hp
  have hcanon : ATG.CanonicalStrings.Canon E := by
    obtain ⟨body,he,_,_,_,_⟩:=parseMarked_exact hp
    rw [he]
    exact std_mark_canon _
  let e:stdCanonical.Str := ⟨E,hcanon⟩
  obtain ⟨Y,Z,m,l,T,n,b,q,hb,hbody⟩:=(lowerClosure_sem _ _ _ ν s).mp hf e
  rcases hbody with hlegal|hinvalid
  · obtain ⟨F,O,a,hrec⟩:=lowerProjected_expand stdCanonical std_satisfies_V0 d
      (lowerNums stdCanonical q b n T l m) e Z Y hlegal
    have hstd := (std_evalI _ _ _).mp hrec
    have hS : (fun i=>(lowerStrs stdCanonical e Z F O Y a i).val)=
        lowerStrs listModel E Z.val F.val O.val Y.val a.val := by
      funext i
      by_cases hi:i<5
      · interval_cases i <;> rfl
      · simp [lowerStrs,e,show i≠0 by omega,show i≠1 by omega,show i≠2 by omega,show i≠3 by omega,show i≠4 by omega]
    rw [hS,lowerNums_std] at hstd
    exact legalLowerRecord_failure E C hp q b n T l m d _ _ _ _ _ hstd
  · obtain ⟨F,O,a,hrec⟩:=lowerVirtual_expand stdCanonical std_satisfies_V0 (invalidLowerRecord d)
      (invalidLower_noeq d) (lowerNums stdCanonical q b n T l m) e Z Y hinvalid
    have hstd := (std_evalI _ _ _).mp hrec
    have hS : (fun i=>(lowerStrs stdCanonical e Z F O Y a i).val)=
        lowerStrs listModel E Z.val F.val O.val Y.val a.val := by
      funext i
      by_cases hi:i<5
      · interval_cases i <;> rfl
      · simp [lowerStrs,e,show i≠0 by omega,show i≠1 by omega,show i≠2 by omega,show i≠3 by omega,show i≠4 by omega]
    rw [hS,lowerNums_std] at hstd
    exact (invalidLower_reject_legal q b n T l m d E _ _ _ _ _ C hp hstd).elim

theorem original_lower_standard_exact (d : Nat) (ν : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical ν s (OriginalLower d)↔NativeFixedFailure d :=
  ⟨original_lower_implies_failure d ν s,fun h=>original_lower_standard_of_failure d h ν s⟩

theorem original_lower_false_exact (d : Nat) (ν : NEnv stdCanonical) (s : SEnv stdCanonical) :
    (¬Holds stdCanonical ν s (OriginalLower d))↔NativeFixedSolver d := by
  rw [original_lower_standard_exact]
  exact (nativeSolver_iff_not_failure d).symm

#print axioms legalLowerRecord_failure
#print axioms original_lower_implies_failure
#print axioms original_lower_standard_exact
#print axioms original_lower_false_exact
end
end PaperI.HardNative
