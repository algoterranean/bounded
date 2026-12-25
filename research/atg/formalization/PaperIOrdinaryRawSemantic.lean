import PaperIStandardCNFRecovery
import PaperINativeSATStandardBridge

/-! Exact standard old-language ordinary SAT versus the executable
raw parser, using all recovered actual clause windows and literal names. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace PaperI.OrdinaryRawSemantic
open ATG.PaperII ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open PaperI.Native PaperI.NativeFormula PaperI.StandardLiteralPartition PaperI.StandardTokenRecovery
open PaperI.StandardCNFRecovery PaperI.StandardRawPartition
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.NativeSATStandardBridge
open PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixTokens PaperI.PrefixStandard
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
abbrev SM := stdCanonical
noncomputable section

theorem clause_fold_le (ls : List Literal) (k u : Nat) :
    ls.foldl (fun m l=>max m (l.zeroBasedName+1)) k  ≤  u  ↔ 
      k  ≤  u  ∧  ∀ l∈ls,l.zeroBasedName+1  ≤  u := by
  induction ls generalizing k with
  | nil=>simp
  | cons l ls ih=>
    simp only [List.foldl_cons,ih,max_le_iff,List.mem_cons]
    constructor
    · rintro ⟨⟨hk,hl⟩,hs⟩
      exact ⟨hk,fun x hx=>hx.elim (fun he=>he.symm ▸ hl) (hs x)⟩
    · rintro ⟨hk,hs⟩
      exact ⟨⟨hk,hs l (Or.inl rfl)⟩,fun x hx=>hs x (Or.inr hx)⟩

theorem clause_width_le (ls : List Literal) (u : Nat) :
    clauseWidth ls  ≤  u  ↔  ∀ l∈ls,l.zeroBasedName+1  ≤  u := by
  unfold clauseWidth
  rw [clause_fold_le];simp

theorem formula_fold_le (f : CNF) (k u : Nat) :
    f.foldl (fun m c=>max m (clauseWidth c)) k  ≤  u  ↔ 
      k  ≤  u  ∧  ∀ c∈f,∀ l∈c,l.zeroBasedName+1  ≤  u := by
  induction f generalizing k with
  | nil=>simp
  | cons c f ih=>
    simp only [List.foldl_cons,ih,max_le_iff,clause_width_le,List.mem_cons]
    constructor
    · rintro ⟨⟨hk,hc⟩,hf⟩
      exact ⟨hk,fun x hx=>hx.elim (fun he=>he.symm ▸ hc) (hf x)⟩
    · rintro ⟨hk,hf⟩
      exact ⟨⟨hk,hf c (Or.inl rfl)⟩,fun x hx=>hf x (Or.inr hx)⟩

theorem formula_width_le (f : CNF) (u : Nat) :
    formulaWidth f  ≤  u  ↔  ∀ c∈f,∀ l∈c,l.zeroBasedName+1  ≤  u := by
  unfold formulaWidth
  rw [formula_fold_le];simp

theorem formula_width_attained (f : CNF) (h:0  <  formulaWidth f) :
    ∃ c∈f,∃ l∈c,l.zeroBasedName+1=formulaWidth f := by
  by_contra! hn
  have hu : formulaWidth f  ≤  formulaWidth f-1 :=
    (formula_width_le f _).mpr (fun c hc l hl=>by
      have hb:=Selector.literal_lt_width hc hl
      have hne:=hn c hc l hl
      omega)
  omega

theorem clause_hit_semantic (R : Nat  →  Nat  →  Prop) (start L : Nat) (c : List Literal)
    (hd:ClauseData R start L c) (A : SM.Str) :
    RawHitI SM (RawWindowCode SM R start L) (fun i=>SM.bit i A)  ↔ 
      ∃ l∈c,(bitAt A.val l.zeroBasedName ↔ l.positive=true) := by
  unfold RawHitI
  constructor
  · rintro ⟨i,n,p,hl,hbit⟩
    let i' : Nat:=i
    let n' : Nat:=n
    let p' : Nat:=p
    let l : Literal:=⟨n',decide (p'=1)⟩
    have he:LitAtStd (RawWindowCode SM R start L) i' l := (rawLiteral_std _ i' n' p').mp hl |>.2
    have hL: l∈c := (hd.lits _).mp ⟨i',he⟩
    refine ⟨l,hL,?_⟩
    change (bitAt A.val n'  ↔  decide (p'=1)=true)
    have hb : bitAt A.val n' ↔ p'=1 := by
      change (ATG.NonstandardStrings.rawBit n' A.val  ↔  p'=1) at hbit
      simpa [bitAt,ATG.NonstandardStrings.rawBit] using hbit
    simpa using hb
  · rintro ⟨l,hm,hbit⟩
    obtain ⟨i,hl⟩:=(hd.lits l).mpr hm
    refine ⟨i,l.zeroBasedName,bitNat l.positive,literal_to_raw _ _ _ hl,?_⟩
    change (ATG.NonstandardStrings.rawBit l.zeroBasedName A.val  ↔  bitNat l.positive=1)
    cases he:l.positive  <;> simpa [bitNat,bitAt,ATG.NonstandardStrings.rawBit,he] using hbit

theorem rawData_nonempty {V : SM.Str} {N : Nat} {f : CNF}
    (hd:CNFData (GlobalRawCode SM V N) 0 N f) (h:N=0) : f=[] := by
  cases hd with
  | done k=>rfl
  | next k N L c f hL hd hp=>
    have hl := (cnf_data_tokens hp).1
    omega

theorem recover_valid (V : SM.Str) (h:RawValidI SM V) :
    ∃ N : Nat,∃ f : CNF,
      V.val.length=3*N+1 ∧ bitAt V.val (3*N) ∧ 
      GlobalRawGrammar SM (GlobalRawCode SM V N) N ∧ 
      CNFData (GlobalRawCode SM V N) 0 N f ∧ V.val=encodeCNF f := by
  obtain ⟨N,hL,hm,hg⟩:=h
  let N' : Nat:=N
  have h3 : (show Nat from nv SM 3)=3 := std_nvI 3
  have hL' : V.val.length=3*N'+1 := by
    change V.val.length=(show Nat from nv SM 3)*N'+1 at hL
    rwa [h3] at hL
  have hm' : bitAt V.val (3*N') := by
    change ATG.NonstandardStrings.rawBit ((show Nat from nv SM 3)*N') V.val at hm
    rw [h3] at hm
    exact hm
  obtain ⟨f,hd⟩:=decode_partition (raw_global_partition _ N' hg)
  have ht:=cnf_data_tokens hd
  have hN:(cnfTokens f).length=N' := by simpa using ht.1
  exact ⟨N',f,hL',hm',hg,hd,recover_raw_word V N' f hL' hm' hN ht.2⟩

theorem raw_verifier_standard_sound {V A : SM.Str} {N : Nat} {f : CNF}
    (hd:CNFData (GlobalRawCode SM V N) 0 N f) (h:GlobalRawVerifier SM V A N) :
    ∃ a : Bits,semanticVerify f a=true := by
  obtain ⟨hlen,hm,hg,cap,hA,hmark,hwidth,hmax,hsat⟩:=h
  let cap' : Nat:=cap
  have hA' : A.val.length=cap'+2 := by change A.val.length=cap'+1+1 at hA;omega
  have hall : ∀ c∈f,∀ l∈c,l.zeroBasedName  ≤  cap' := by
    intro c hc l hl
    obtain ⟨i,L,hi,hN,d⟩:=clause_data_member_window hd c hc
    obtain ⟨j,hj⟩:=(d.lits l).mpr hl
    exact hwidth i L d.grammar j l.zeroBasedName (bitNat l.positive)
      (literal_to_raw _ _ _ hj)
  have hw:formulaWidth f  ≤  A.val.length := by
    apply (formula_width_le f _).mpr
    intro c hc l hl
    have h:=hall c hc l hl
    omega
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
  exact ⟨A.val.take (formulaWidth f),Selector.restrict_verifies f A.val hw hbody⟩

theorem raw_verifier_standard_complete {V : SM.Str} {N : Nat} {f : CNF}
    (hd:CNFData (GlobalRawCode SM V N) 0 N f)
    (hL:V.val.length=3*N+1) (hm:bitAt V.val (3*N))
    (hg:GlobalRawGrammar SM (GlobalRawCode SM V N) N)
    (a : Bits) (ha:semanticVerify f a=true) (hpos:0  <  formulaWidth f) :
    ∃ A : SM.Str,GlobalRawVerifier SM V A N := by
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
  refine ⟨A,hL',hm',hg,cap,?_,?_,?_,?_,?_⟩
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

#print axioms clause_fold_le
#print axioms clause_width_le
#print axioms formula_fold_le
#print axioms formula_width_le
#print axioms formula_width_attained
#print axioms clause_hit_semantic
#print axioms rawData_nonempty
#print axioms recover_valid
#print axioms raw_verifier_standard_sound
#print axioms raw_verifier_standard_complete
end
end PaperI.OrdinaryRawSemantic
