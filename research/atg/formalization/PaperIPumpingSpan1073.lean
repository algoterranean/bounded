import PaperIPumpingModelParse1073
import PaperIPumpingCut1072

namespace ATG.PaperIPumpingSpan1073
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATG.PaperIPumpingModelParse1073 ATG.GuardedResourcePrograms
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIICNBareRecords
open ATGPaperIIICNBareLaws ATGPaperIIICNBareTotal ATGPaperIIICNBareInverse
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent

/-- Only the exact doubling rule restrictions, to be supplied by the
literal grammar generator. Start label zero; A_i=i+1. -/
structure DoublingTables (M : Model) (T B : M.Str) : Prop where
  leaf : ∀ a t, (t=M.zero ∨ t=M.one)→M.bit (pairM M a t) T→a=M.zero∨a=M.one
  branch : ∀ a l r,M.bit (idxM M a l r) B→l=r ∧ l≠M.zero ∧ (a=M.zero∨a=suc M l)

def GoodSpan (M : Model) (s : SEnv M) (C a d : M.Num) : Prop :=
  ∃ h,M.le h C ∧ Rel M cnExp s h d ∧ (a=M.zero∨a=suc M h)

def Observed (M : Model) (P : M.Str) (C j a i k : M.Num) : Prop :=
  M.le a C ∧ M.le i C ∧ M.le k C ∧
  pbit M P j 0 a ∧ pbit M P j 1 i ∧ pbit M P j 2 k

def Bad (M : Model) (s : SEnv M) (P : M.Str) (C j : M.Num) : Prop :=
  ∃ a,M.le a C ∧ ∃ i,M.le i C ∧ ∃ k,M.le k C ∧ ∃ d,M.le d C ∧
    pbit M P j 0 a ∧ pbit M P j 1 i ∧ pbit M P j 2 k ∧ M.add i d=k ∧ ¬GoodSpan M s C a d

/-- Free nums j,C; P at string slot zero. Bounded actual row property. -/
def badFormula : Formula :=
  let j:=free 0; let C:=free 1
  (ex C fun a=>ex C fun i=>ex C fun k=>ex C fun d=>
    conj [fb j 0 a,fb j 1 i,fb j 2 k,eq (add i d) k,
      neg (ex C fun h=>conj [GraphAt cnExp h d,or (eq a (lit 0)) (eq a (add h (lit 1)))])]) 0

theorem badFormula_eval (M : Model) (HV : Satisfies M V0.Axiom)
    (ns : NEnv M) (ss : SEnv M) :
    Eval M ns ss badFormula ↔ Bad M ss (ss 0) (ns 1) (ns 0) := by
  let A:=basic_facts M HV ss
  have hOne := nv_one A HV ss
  simp only [badFormula,Bad,GoodSpan,ex,conj,fb,fp,idxE,pair,bit,free,eq,add,
    GrammarParseFormula.and,GrammarParseFormula.or,neg,lit,Eval,graphAt_eval,pairT_model,
    numVal_eq,evalTerm,push,pbit,idxM,suc,hOne,show nv M 0=M.zero from rfl,and_true,Nat.zero_add]

theorem max_bad (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (P : M.Str) (C N j : M.Num) (hj : strict M j N) (hb : Bad M s P C j)
    (hs : s 0=P) :
    ∃ t,strict M t N ∧ Bad M s P C t ∧ ∀ v, strict M t v→strict M v N→¬Bad M s P C v := by
  let A:=basic_facts M HV s
  obtain ⟨Z,hZ,h⟩ := comprehension_of_satisfies M HV badFormula (fun _=>C) s N
  have he (i : M.Num) (hi : strict M i N) : M.bit i Z ↔ Bad M s P C i := by
    rw [h i hi,badFormula_eval M HV,hs]; rfl
  have hb' := (he j hj).mpr hb
  have hz : M.length Z≠M.zero := by
    intro hz
    have hh := A.L1 j Z hb'
    rw [hz] at hh
    exact hh.2 (A.B7 _ _ hh.1 (A.B9 _))
  obtain ⟨t,ht,hEq⟩ := A.B12 (M.length Z) hz
  have ht' : strict M t N := strict_le_trans A HV s _ _ _ ((A.B11 _ _).mp (le_refl A _)) (hEq.symm ▸ hZ)
  have htbit := A.L2 t Z hEq
  refine ⟨t,ht',(he t ht').mp htbit,?_⟩
  intro v htv hvN hv
  have hvl := A.L1 v Z ((he v hvN).mpr hv)
  have hvt : M.le v t := (A.B11 _ _).mpr (hEq.symm ▸ hvl)
  exact htv.2 (A.B7 _ _ htv.1 hvt)

theorem field_unique (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q n N : M.Num) (P : M.Str) (H : Shape M q n N P)
    (j : M.Num) (hj : strict M j N) (f : Nat) (hf : f≤6)
    (a b : M.Num) (ha : M.le a (capM M q n N)) (hb : M.le b (capM M q n N))
    (h1 : pbit M P j f a) (h2 : pbit M P j f b) : a=b := by
  let A:=basic_facts M HV s
  obtain ⟨v,hv,hu⟩ := H.1 j hj (nv M f) (nv_le A _ _ hf)
  exact ((hu a ha).mp h1).trans ((hu b hb).mp h2).symm

theorem span_bounds (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q n N : M.Num) : M.le n (capM M q n N) ∧ M.le q (capM M q n N) ∧
    M.le N (capM M q n N) := by
  let A:=basic_facts M HV s
  unfold capM
  have h1 : M.le n (M.add q n) := by rw [add_comm A HV s]; exact A.B8 _ _
  have h2 : M.le N (M.add (M.add q n) N) := by rw [add_comm A HV s]; exact A.B8 _ _
  exact ⟨le_trans A HV s _ _ _ h1 (le_trans A HV s _ _ _ (A.B8 _ _) (A.B8 _ _)),
    le_trans A HV s _ _ _ (A.B8 _ _) (le_trans A HV s _ _ _ (A.B8 _ _) (A.B8 _ _)),
    le_trans A HV s _ _ _ h2 (A.B8 _ _)⟩

theorem observed_span (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q n N : M.Num) (P F T B : M.Str) (H : Check M q n N P F T B)
    (j a i k : M.Num) (hj : strict M j N) (ho : Observed M P (capM M q n N) j a i k) :
    strict M a q ∧ strict M i k ∧ M.le k n := by
  obtain ⟨a',ha,i',hi,k',hk,p,hp,l,hl,r,hr,b,hb,H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11,H12⟩ := H.2.2.2.2 j hj
  have he1 := field_unique M HV s q n N P H.2.2.1 j hj 0 (by decide) a' a ha ho.1 H1 ho.2.2.2.1
  have he2 := field_unique M HV s q n N P H.2.2.1 j hj 1 (by decide) i' i hi ho.2.1 H2 ho.2.2.2.2.1
  have he3 := field_unique M HV s q n N P H.2.2.1 j hj 2 (by decide) k' k hk ho.2.2.1 H3 ho.2.2.2.2.2
  exact ⟨he1 ▸ H8,he2 ▸ he3 ▸ H9,he3 ▸ H10⟩

theorem all_good (M : Model) (HV : Satisfies M V0.Axiom)
    (q n N : M.Num) (P F T B : M.Str) (H : Check M q n N P F T B)
    (HT : DoublingTables M T B) :
    ∀ j,strict M j N→¬Bad M (fun _=>P) P (capM M q n N) j := by
  let ss : SEnv M:=fun _=>P
  let A:=basic_facts M HV ss
  let C:=capM M q n N
  intro j hj hjb
  obtain ⟨t,ht,htb,hmax⟩ := max_bad M HV ss P C N j hj hjb rfl
  obtain ⟨a,ha,i,hi,k,hk,d,hd,hA,hI,hK,hD,hBad⟩ := htb
  obtain ⟨a',ha',i',hi',k',hk',p,hp,l,hl,r,hr,b,hb,H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11,H12⟩ := H.2.2.2.2 t ht
  have u1 := field_unique M HV ss q n N P H.2.2.1 t ht 0 (by decide) a' a ha' ha H1 hA
  have u2 := field_unique M HV ss q n N P H.2.2.1 t ht 1 (by decide) i' i hi' hi H2 hI
  have u3 := field_unique M HV ss q n N P H.2.2.1 t ht 2 (by decide) k' k hk' hk H3 hK
  subst a'; subst i'; subst k'
  apply hBad
  rcases H11 with ⟨h0,hSucc,hTerm⟩|⟨h1,htl,hlN,htr,hrN,hlr,hpl,hpr,hli,hrk,s,hs,aL,haL,aR,haR,hls,hrs,hlA,hrA,hRule⟩
  · have hd1 : d=M.one := add_cancel_left A HV ss i d M.one (hD.trans hSucc)
    have hlabel : a=M.zero∨a=M.one := by
      rcases hTerm with h|h
      · exact HT.leaf a M.one (Or.inr rfl) h.2
      · exact HT.leaf a M.zero (Or.inl rfl) h.2
    refine ⟨M.zero,A.B9 _,hd1.symm ▸ cn_zero M ss,?_⟩
    rw [suc,zero_add A HV ss]
    exact hlabel
  · obtain ⟨hEq,hNZ,hPar⟩ := HT.branch a aL aR hRule
    have hLObs : Observed M P C l aL i s := ⟨haL,hi,hs,hlA,hli,hls⟩
    have hRObs : Observed M P C r aR s k := ⟨haR,hs,hk,hrA,hrs,hrk⟩
    have hLspan := observed_span M HV ss q n N P F T B H l aL i s hlN hLObs
    have hRspan := observed_span M HV ss q n N P F T B H r aR s k hrN hRObs
    obtain ⟨dL,heL⟩ := (le_difference A HV ss i s).mp hLspan.2.1.1
    obtain ⟨dR,heR⟩ := (le_difference A HV ss s k).mp hRspan.2.1.1
    have hdl : M.le dL C := by
      have hsl : M.le dL s := by rw [←heL,add_comm A HV ss]; exact A.B8 _ _
      exact le_trans A HV ss _ _ _ hsl hs
    have hdr : M.le dR C := by
      have hkr : M.le dR k := by rw [←heR,add_comm A HV ss]; exact A.B8 _ _
      exact le_trans A HV ss _ _ _ hkr hk
    have hLgood : GoodSpan M ss C aL dL := by
      by_contra hnot
      exact hmax l htl hlN ⟨aL,haL,i,hi,s,hs,dL,hdl,hlA,hli,hls,heL,hnot⟩
    have hRgood : GoodSpan M ss C aR dR := by
      by_contra hnot
      exact hmax r htr hrN ⟨aR,haR,s,hs,k,hk,dR,hdr,hrA,hrs,hrk,heR,hnot⟩
    obtain ⟨eL,heLb,hGL,heLa⟩ := hLgood
    obtain ⟨eR,heRb,hGR,heRa⟩ := hRgood
    have hLa : aL=suc M eL := heLa.resolve_left hNZ
    have hRa : aR=suc M eR := heRa.resolve_left (hEq ▸ hNZ)
    have hExp : eL=eR := A.B2 _ _ (hLa.symm.trans (hEq.trans hRa))
    subst eR
    have hDD : dL=dR := cn_functional A HV ss eL dL dR hGL hGR
    have hsum : d=M.add dL dR := by
      apply add_cancel_left A HV ss i
      rw [hD,←add_assoc A HV ss,heL,heR]
    have hDouble : Rel M cnExp ss (suc M eL) d := by
      rw [hsum,←hDD]
      exact cn_forward A HV ss _ _ hGL
    obtain ⟨eNew,hbound,hNew⟩ := cn_graph_exists A HV ss d (cn_image_pow2 A HV ss _ _ hDouble)
    have heNew := cn_inverse_functional A HV ss eNew (suc M eL) d hNew hDouble
    subst eNew
    refine ⟨suc M eL,le_trans A HV ss _ _ _ hbound hd,hDouble,?_⟩
    rwa [hLa] at hPar

theorem root_span_power (M : Model) (HV : Satisfies M V0.Axiom)
    (q n N : M.Num) (P F T B : M.Str) (H : Check M q n N P F T B)
    (HT : DoublingTables M T B) :
    ∃ h,Rel M cnExp (fun _=>P) h n := by
  let ss : SEnv M:=fun _=>P
  let A:=basic_facts M HV ss
  have hN : strict M M.zero N := by
    refine ⟨A.B9 _,?_⟩
    intro hz
    have he := H.2.1
    rw [←hz,suc,zero_add A HV ss,two_mul A HV ss] at he
    have hn1 := one_le_positive A HV ss n H.1
    have h2 := add_mono2 A HV ss M.one M.one n n hn1 hn1
    have hs := add_strict_left A HV ss M.zero M.one M.one (one_positive A HV ss)
    rw [A.B3] at hs
    rw [←he] at h2
    exact hs.2 (A.B7 _ _ hs.1 h2)
  have hc := (span_bounds M HV ss q n N).1
  have h0 := H.2.2.2.1
  have hgood : GoodSpan M ss (capM M q n N) M.zero n := by
    by_contra hbad
    exact all_good M HV q n N P F T B H HT M.zero hN
      ⟨M.zero,A.B9 _,M.zero,A.B9 _,n,hc,n,hc,h0.1,h0.2.1,h0.2.2.1,zero_add A HV ss n,hbad⟩
  obtain ⟨h,_,hg,_⟩ := hgood
  exact ⟨h,hg⟩

#print axioms badFormula_eval
#print axioms max_bad
#print axioms field_unique
#print axioms span_bounds
#print axioms observed_span
#print axioms all_good
#print axioms root_span_power
end ATG.PaperIPumpingSpan1073
