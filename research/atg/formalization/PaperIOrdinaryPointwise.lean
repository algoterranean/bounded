import PaperIOrdinaryAllWords

/-! Exact standard old-language ordinary SAT versus the executable
raw parser, using all recovered actual clause windows and literal names. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace PaperI.OrdinaryPointwise
open PaperI.OrdinaryRawSemantic
open ATG.PaperII ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open PaperI.Native PaperI.NativeFormula PaperI.StandardLiteralPartition PaperI.StandardTokenRecovery
open PaperI.StandardCNFRecovery PaperI.StandardRawPartition
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.NativeSATStandardBridge
open PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixTokens PaperI.PrefixStandard
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section

theorem raw_verifier_point_sound {V A : SM.Str} {N : Nat} {f : CNF}
    (hd:CNFData (GlobalRawCode SM V N) 0 N f) (h:GlobalRawVerifier SM V A N) :
    ∃ a : Bits,A.val=mark a ∧ semanticVerify f a=true := by
  obtain ⟨hlen,hm,hg,cap,hA,hmark,hwidth,hmax,hsat⟩:=h
  let cap' : Nat:=cap
  have hA' : A.val.length=cap'+2 := by change A.val.length=cap'+1+1 at hA;omega
  have hall : ∀ c∈f,∀ l∈c,l.zeroBasedName  ≤  cap' := by
    intro c hc l hl
    obtain ⟨i,L,hi,hN,d⟩:=clause_data_member_window hd c hc
    obtain ⟨j,hj⟩:=(d.lits l).mpr hl
    exact hwidth i L d.grammar j l.zeroBasedName (bitNat l.positive)
      (literal_to_raw _ _ _ hj)
  have hupper : formulaWidth f≤cap'+1 := (formula_width_le f _).mpr (by
    intro c hc l hl;have:=hall c hc l hl;omega)
  have hlower : cap'+1≤formulaWidth f := by
    obtain ⟨i,L,j,p,d,hL⟩:=hmax
    let i' : Nat:=i
    let L' : Nat:=L
    let s : SEnv SM:=fun _=>V
    let BF:=basic_facts SM std_satisfies_V0 s
    have hi : i' < N := by
      obtain ⟨_,_,hop,_,_,_,_⟩:=clause_delimitersI BF std_satisfies_V0 s L _ d
      have hh:=hop.2.1
      change i'+0 ≤ N ∧ i'+0 ≠ N at hh
      omega
    obtain ⟨c,hcf,dc⟩:=cnf_data_window_member hd i' L' (Nat.zero_le _) hi d
    have he:LitAtStd (RawWindowCode SM (GlobalRawCode SM V N) i' L') j ⟨cap',decide ((show Nat from p)=1)⟩ :=
      (rawLiteral_std _ j cap' p).mp hL |>.2
    have hh:=Selector.literal_lt_width hcf ((dc.lits _).mp ⟨j,he⟩)
    change cap'<formulaWidth f at hh
    omega
  have hwExact : formulaWidth f=cap'+1 := Nat.le_antisymm hupper hlower
  have hw:formulaWidth f ≤ A.val.length := by omega
  have hbody : Selector.bodyTrue f A.val := by
    intro c hc
    obtain ⟨i,L,hi,hN,d⟩:=clause_data_member_window hd c hc
    obtain ⟨l,hl,hbit⟩:=(clause_hit_semantic _ _ _ _ d A).mp (hsat i L d.grammar)
    have hj : l.zeroBasedName < A.val.length := by have h:=hall c hc l hl;omega
    refine ⟨l,hl,?_⟩
    unfold litTrue
    rw [List.getElem?_eq_getElem hj]
    have hb : A.val.getD l.zeroBasedName false=A.val[l.zeroBasedName] := by
      simp [List.getD_eq_getElem?_getD,hj]
    change (A.val.getD l.zeroBasedName false=true ↔ l.positive=true) at hbit
    rw [hb] at hbit
    exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr hbit)
  refine ⟨A.val.take (formulaWidth f),?_,Selector.restrict_verifies f A.val hw hbody⟩
  have hm' : A.val[cap'+1]?=some true := by
    change (A.val[cap'+1]?).getD false=true at hmark
    cases he:A.val[cap'+1]? <;> simp_all
  have hdrop : A.val.drop (formulaWidth f)=[true] := by
    have h := List.drop_eq_getElem_cons (l:=A.val) (i:=formulaWidth f) (by omega : formulaWidth f<A.val.length)
    rw [h]
    have ht : A.val.drop (formulaWidth f+1)=[] := List.drop_eq_nil_iff.mpr (by omega)
    rw [ht]
    have hv:A.val[formulaWidth f]=true := by
      have h' : A.val[formulaWidth f]?=some true := hwExact.symm ▸ hm'
      rw [List.getElem?_eq_getElem (by omega : formulaWidth f<A.val.length)] at h'
      exact Option.some.inj h'
    rw [hv]
  unfold mark
  rw [←hdrop,List.take_append_drop]

theorem raw_verifier_point_complete {V : SM.Str} {N : Nat} {f : CNF}
    (hd:CNFData (GlobalRawCode SM V N) 0 N f)
    (hL:V.val.length=3*N+1) (hm:bitAt V.val (3*N))
    (hg:GlobalRawGrammar SM (GlobalRawCode SM V N) N)
    (a : Bits) (ha:semanticVerify f a=true) (hpos:0  <  formulaWidth f) :
    GlobalRawVerifier SM V (⟨mark a,std_mark_canon a⟩ : SM.Str) N := by
  let A : SM.Str:=⟨mark a,std_mark_canon a⟩
  obtain ⟨haL,hbody⟩:=(Selector.semantic_iff f a).mp ha
  let cap := formulaWidth f-1
  have hcap:cap+1=formulaWidth f := by dsimp [cap];omega
  have h3 : (show Nat from nv SM 3)=3 := std_nvI 3
  have hL' : SM.length V=suc SM (SM.mul (nv SM 3) N) := by
    change V.val.length=(show Nat from nv SM 3)*N+1
    rwa [h3]
  have hm' : SM.bit (SM.mul (nv SM 3) N) V := by
    change ATG.NonstandardStrings.rawBit ((show Nat from nv SM 3)*N) V.val
    rw [h3];exact hm
  refine ⟨hL',hm',hg,cap,?_,?_,?_,?_,?_⟩
  · change (mark a).length=cap+1+1
    simp [mark,haL,hcap]
  · change bitAt (mark a) (cap+1)
    rw [hcap,←haL]
    simp [bitAt,mark]
  · intro i L hc j n p hl
    let i' : Nat:=i
    let L' : Nat:=L
    let j' : Nat:=j
    let n' : Nat:=n
    let p' : Nat:=p
    let s : SEnv SM:=fun _=>V
    let BF:=basic_facts SM std_satisfies_V0 s
    have hcB:=clauseWindow_boundsI BF std_satisfies_V0 s N i L hc
    have hi : i' < N := by
      obtain ⟨_,_,hop,_,_,_,_⟩:=clause_delimitersI BF std_satisfies_V0 s L _ hc
      have hh:=hop.2.1
      change i'+0 ≤ N ∧ i'+0 ≠ N at hh
      omega
    obtain ⟨c,hcf,d⟩:=cnf_data_window_member hd i' L' (Nat.zero_le _) hi hc
    have hl':=(rawLiteral_std _ j' n' p').mp hl |>.2
    have hlmem:⟨n',decide (p'=1)⟩∈c := (d.lits _).mp ⟨j',hl'⟩
    have hb:=Selector.literal_lt_width hcf hlmem
    change n'  <  formulaWidth f at hb
    change n' ≤ cap
    omega
  · obtain ⟨c,hc,l,hl,he⟩:=formula_width_attained f hpos
    obtain ⟨i,L,_,_,d⟩:=clause_data_member_window hd c hc
    obtain ⟨j,hj⟩:=(d.lits l).mpr hl
    have he' : l.zeroBasedName=cap := by dsimp [cap];omega
    exact ⟨i,L,j,bitNat l.positive,d.grammar,he' ▸ literal_to_raw _ _ _ hj⟩
  · intro i L hc
    let i' : Nat:=i
    let L' : Nat:=L
    let s : SEnv SM:=fun _=>V
    let BF:=basic_facts SM std_satisfies_V0 s
    have hi : i' < N := by
      obtain ⟨_,_,hop,_,_,_,_⟩:=clause_delimitersI BF std_satisfies_V0 s L _ hc
      have hh:=hop.2.1
      change i'+0 ≤ N ∧ i'+0 ≠ N at hh
      omega
    obtain ⟨c,hcf,d⟩:=cnf_data_window_member hd i' L' (Nat.zero_le _) hi hc
    obtain ⟨l,hl,htrue⟩:=hbody c hcf
    have hj : l.zeroBasedName < a.length := haL ▸ Selector.literal_lt_width hcf hl
    have he : (mark a).getD l.zeroBasedName false=a.getD l.zeroBasedName false := mark_getD_data hj
    have hbit : bitAt A.val l.zeroBasedName ↔ l.positive=true := by
      change ((mark a).getD l.zeroBasedName false=true ↔ _)
      rw [he]
      unfold litTrue at htrue
      rw [List.getElem?_eq_getElem hj] at htrue
      have hval : a.getD l.zeroBasedName false=a[l.zeroBasedName] := by simp [List.getD_eq_getElem?_getD,hj]
      rw [hval]
      exact (Bool.eq_iff_iff.mp (beq_iff_eq.mp htrue))
    exact (clause_hit_semantic _ _ _ _ d A).mpr ⟨l,hl,hbit⟩


theorem ordinary_pointwise (V A : SM.Str) :
    Eval SM (fun _=>SM.zero) (rawInputs SM V A) ordinaryRawVerifierFormula ↔
      RawParser.verify V.val A.val=true := by
  constructor
  · intro h
    change Eval SM _ _ actualRawVerifierFormula ∨ Eval SM _ _ emptyCase at h
    rcases h with h|h
    · let s:=rawInputs SM V A
      let BF:=basic_facts SM std_satisfies_V0 s
      obtain ⟨N,hv⟩:=(actualRawVerifierFormula_semI BF std_satisfies_V0 s (fun _=>SM.zero)).mp h
      obtain ⟨N',f,hL,hm,hg,hd,he⟩:=recover_valid V ⟨N,hv.1,hv.2.1,hv.2.2.1⟩
      have h3:(show Nat from nv SM 3)=3 := std_nvI 3
      have hN:(show Nat from N)=N' := by
        have hl:=hv.1
        change V.val.length=(show Nat from nv SM 3)*(show Nat from N)+1 at hl
        rw [h3] at hl
        omega
      rw [hN] at hv
      obtain ⟨a,hA,ha⟩:=raw_verifier_point_sound hd hv
      exact (RawParser.verify_iff _ _).mpr ⟨a,hA.symm,f,he.symm,ha⟩
    · have hv:V.val.length=1 := h.1
      have ha:A.val.length=1 := h.2.2.1
      have vb:bitAt V.val 0 := h.2.1
      have ab:bitAt A.val 0 := h.2.2.2
      have one (l:Bits) (hl:l.length=1) (hb:bitAt l 0) : l=[true] := by
        cases l with
        | nil=>simp at hl
        | cons b rest=>
          have hr:rest=[] := by simpa using hl
          subst rest
          cases b <;> simp_all [bitAt]
      rw [one _ hv vb,one _ ha ab]
      decide
  · intro h
    obtain ⟨a,ha,f,hf,hv⟩:=(RawParser.verify_iff _ _).mp h
    have hv0:=PaperI.StandardGrammarConverse.encoded_raw_valid V f hf.symm
    obtain ⟨N,g,hL,hm,hg,hd,he⟩:=recover_valid V hv0
    have hfg : f=g := RawParser.formula_encoding_injective (hf.trans he)
    subst g
    by_cases hnil:f=[]
    · subst f
      have hA:a=[] := by
        have hlen := (Selector.semantic_iff [] a).mp hv |>.1
        simpa [formulaWidth] using hlen
      subst a
      change Eval SM _ _ actualRawVerifierFormula ∨ Eval SM _ _ emptyCase
      apply Or.inr
      change V.val.length=1∧bitAt V.val 0∧A.val.length=1∧bitAt A.val 0
      rw [←hf,←ha]
      simp [encodeCNF,bitAt]
    · have hpos:0<formulaWidth f := by
        obtain ⟨c,cs,hc⟩:=List.exists_cons_of_ne_nil hnil
        have hcf:c∈f := by rw [hc];simp
        obtain ⟨l,hl,htrue⟩:=((Selector.semantic_iff f a).mp hv).2 c hcf
        have hb:=Selector.literal_lt_width hcf hl
        omega
      let s:=rawInputs SM V A
      let BF:=basic_facts SM std_satisfies_V0 s
      apply Or.inl
      apply (actualRawVerifierFormula_semI BF std_satisfies_V0 s (fun _=>SM.zero)).mpr
      refine ⟨N,?_⟩
      have heA:A=(⟨mark a,std_mark_canon a⟩ : SM.Str) := Subtype.ext ha.symm
      change GlobalRawVerifier SM V A N
      rw [heA]
      exact raw_verifier_point_complete hd hL hm hg a hv hpos

theorem ordinary_pointwise_marked (F a : Bits) :
    Eval listModel (fun _=>listModel.zero) (rawInputs listModel (mark F) (mark a)) ordinaryRawVerifierFormula ↔
      RawParser.verify (mark F) (mark a)=true := by
  let V : SM.Str:=⟨mark F,std_mark_canon F⟩
  let A : SM.Str:=⟨mark a,std_mark_canon a⟩
  exact (std_evalI (fun _=>SM.zero) (rawInputs SM V A) ordinaryRawVerifierFormula).symm.trans (ordinary_pointwise V A)

#print axioms ordinary_pointwise
#print axioms ordinary_pointwise_marked
#print axioms raw_verifier_point_sound
#print axioms raw_verifier_point_complete
end
end PaperI.OrdinaryPointwise
