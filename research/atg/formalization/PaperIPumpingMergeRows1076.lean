import PaperIPumpingMergeShape1076

/-! Literal Row and Check reconstruction from the actual merged seven
field relation. Every target index and value used by the physical row
checker is explicitly bounded, including parent/child backreferences.
Geometry/relocation obligations remain those in the exact source local
relations, not supplied final parse bits. -/
namespace ATG.PaperIPumpingFieldMerge1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModEntail ATGPaperIIICNBarePow
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingSpan1073
open ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
open ATG.GuardedResourcePrograms
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

/-- Finite field indexing is the actual old parse checker convention. -/
def mfield (M:Model)(h k C0:M.Num)(O P S L:M.Str)(t:M.Num)(f:Nat)(v:M.Num):Prop:=
    Merged M h k C0 O P S L t (nv M f) v

def MergeRow (M:Model)(h k C0 q n N:M.Num)(O P S L F T B:M.Str)(j:M.Num):Prop:=
  let C:=capM M q n N
  let fb:=mfield M h k C0 O P S L
  ∃ a,M.le a C∧∃ i,M.le i C∧∃ e,M.le e C∧∃ p,M.le p C∧∃ l,M.le l C∧∃ r,M.le r C∧∃ b,M.le b C∧
    fb j 0 a∧fb j 1 i∧fb j 2 e∧fb j 3 p∧fb j 4 l∧fb j 5 r∧fb j 6 b∧
    strict M a q∧strict M i e∧M.le e n∧
    (((b=M.zero∧e=suc M i∧
        ((M.bit i F∧M.bit (pairM M a M.one) T)∨(¬M.bit i F∧M.bit (pairM M a M.zero) T)))∨
      (b=M.one∧strict M j l∧strict M l N∧strict M j r∧strict M r N∧l≠r∧
        fb l 3 j∧fb r 3 j∧fb l 1 i∧fb r 2 e∧
        ∃ x,M.le x C∧∃ aL,M.le aL C∧∃ aR,M.le aR C∧
          fb l 2 x∧fb r 1 x∧fb l 0 aL∧fb r 0 aR∧M.bit (idxM M a aL aR) B))∧
      (j=M.zero∨strict M p j∧fb p 6 M.one∧(fb p 4 j∨fb p 5 j)))

def MergeRoot (M:Model)(h k C0 n:M.Num)(O P S L:M.Str):Prop:=
  let fb:=mfield M h k C0 O P S L
  fb M.zero 0 M.zero∧fb M.zero 1 M.zero∧fb M.zero 2 n∧fb M.zero 3 M.zero

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem physical_bit_iff (h k N C C0:M.Num)(O P S L Y:M.Str)
    (hY:MergeTable M h k N C C0 O P S L Y)(j v:M.Num)(f:Nat)
    (hj:strict M j N)(hf:f≤6)(hv:M.le v C):
    pbit M Y j f v↔mfield M h k C0 O P S L j f v:=by
  unfold pbit mfield
  rw [hY]
  exact ⟨fun hh=>hh.2.2.2,fun hh=>⟨hj,nv_le A _ _ hf,hv,hh⟩⟩

theorem row_from_merged (h k C0 q n N:M.Num)(O P S L Y F T B:M.Str)
    (hY:MergeTable M h k N (capM M q n N) C0 O P S L Y)(j:M.Num)
    (hj:strict M j N)(hRow:MergeRow M h k C0 q n N O P S L F T B j):
    Row M q n N Y F T B j:=by
  let C:=capM M q n N
  have bit_of (t v:M.Num)(f:Nat)(ht:strict M t N)(hf:f≤6)(hv:M.le v C)
      (hbit:mfield M h k C0 O P S L t f v):pbit M Y t f v:=
    (physical_bit_iff A HV ss h k N C C0 O P S L Y hY t v f ht hf hv).mpr hbit
  have hJC:M.le j C:=le_trans A HV ss _ _ _ hj.1 (span_bounds M HV ss q n N).2.2
  obtain ⟨a,ha,i,hi,e,he,p,hp,l,hl,r,hr,b,hb,hA,hI,hE,hP,hL,hR,hB,haq,hie,hen,hbranch,hpar⟩:=hRow
  refine ⟨a,ha,i,hi,e,he,p,hp,l,hl,r,hr,b,hb,
    bit_of j a 0 hj (by decide) ha hA,bit_of j i 1 hj (by decide) hi hI,
    bit_of j e 2 hj (by decide) he hE,bit_of j p 3 hj (by decide) hp hP,
    bit_of j l 4 hj (by decide) hl hL,bit_of j r 5 hj (by decide) hr hR,
    bit_of j b 6 hj (by decide) hb hB,haq,hie,hen,?_,?_⟩
  · rcases hbranch with hLeaf|⟨hTag,hjl,hlN,hjr,hrN,hlr,hLP,hRP,hLI,hRE,x,hx,aL,haL,aR,haR,hLX,hRX,hLA,hRA,hGrammar⟩
    · exact Or.inl hLeaf
    · exact Or.inr ⟨hTag,hjl,hlN,hjr,hrN,hlr,
        bit_of l j 3 hlN (by decide) hJC hLP,bit_of r j 3 hrN (by decide) hJC hRP,
        bit_of l i 1 hlN (by decide) hi hLI,bit_of r e 2 hrN (by decide) he hRE,
        x,hx,aL,haL,aR,haR,bit_of l x 2 hlN (by decide) hx hLX,
        bit_of r x 1 hrN (by decide) hx hRX,bit_of l aL 0 hlN (by decide) haL hLA,
        bit_of r aR 0 hrN (by decide) haR hRA,hGrammar⟩
  · rcases hpar with h0|⟨hpj,hB,hch⟩
    · exact Or.inl h0
    · have hpN:=strict_le_trans A HV ss _ _ _ hpj hj.1
      exact Or.inr ⟨hpj,bit_of p M.one 6 hpN (by decide) (cap_one A HV ss q n N) hB,
        hch.imp (fun h=>bit_of p j 4 hpN (by decide) hJC h) (fun h=>bit_of p j 5 hpN (by decide) hJC h)⟩

theorem root_from_merged (h k C0 q n N:M.Num)(O P S L Y:M.Str)
    (hY:MergeTable M h k N (capM M q n N) C0 O P S L Y)
    (hn:strict M M.zero N)(hRoot:MergeRoot M h k C0 n O P S L):
    pbit M Y M.zero 0 M.zero∧pbit M Y M.zero 1 M.zero∧pbit M Y M.zero 2 n∧pbit M Y M.zero 3 M.zero:=by
  exact ⟨(physical_bit_iff A HV ss h k N _ C0 O P S L Y hY M.zero M.zero 0 hn (by decide) (A.B9 _)).mpr hRoot.1,
    (physical_bit_iff A HV ss h k N _ C0 O P S L Y hY M.zero M.zero 1 hn (by decide) (A.B9 _)).mpr hRoot.2.1,
    (physical_bit_iff A HV ss h k N _ C0 O P S L Y hY M.zero n 2 hn (by decide) (span_bounds M HV ss q n N).1).mpr hRoot.2.2.1,
    (physical_bit_iff A HV ss h k N _ C0 O P S L Y hY M.zero M.zero 3 hn (by decide) (A.B9 _)).mpr hRoot.2.2.2⟩

/-- Exact final physical row assembly. The local obligations are named
separately with actual copied fields, never assumed as final Y bits. -/
theorem assembled_check {h:M.Num}(D:Masks M h)(k q n n':M.Num)(O P S L F W T B:M.Str)
    (HC:Check M q n h P F T B)(hO:OriginTable M D k O)
    (hS:SpanFields M (copySize M D.out.total D.ctx.total D.inn.total k)
      (capM M q n' (copySize M D.out.total D.ctx.total D.inn.total k)) S)
    (hL:LinkFields M (copySize M D.out.total D.ctx.total D.inn.total k)
      (capM M q n' (copySize M D.out.total D.ctx.total D.inn.total k)) L)
    (hn:strict M M.zero n')
    (hCount:suc M (copySize M D.out.total D.ctx.total D.inn.total k)=M.mul (nv M 2) n')
    (hRoot:MergeRoot M h k (capM M q n h) n' O P S L)
    (hRows:∀ j,strict M j (copySize M D.out.total D.ctx.total D.inn.total k)→
      MergeRow M h k (capM M q n h) q n' (copySize M D.out.total D.ctx.total D.inn.total k) O P S L W T B j):
    ∃ Y:M.Str,Check M q n' (copySize M D.out.total D.ctx.total D.inn.total k) Y W T B :=by
  let N':=copySize M D.out.total D.ctx.total D.inn.total k
  let C':=capM M q n' N'
  let C:=capM M q n h
  obtain ⟨Y,hY⟩:=actual_merge A HV ss h k N' C' C O P S L
  have hNpos:strict M M.zero N':=by
    refine ⟨A.B9 _,?_⟩
    intro he
    have hn1:=one_le_positive A HV ss n' hn
    have ht:strict M M.one (nv M 2):=by rw [←nv_one A HV ss];exact nv_strict A 1 2 (by decide)
    change suc M N'=M.mul (nv M 2) n' at hCount
    rw [←he,show suc M M.zero=M.one from nv_one A HV ss] at hCount
    have he2:=mul_mono_left A HV ss M.one n' (nv M 2) hn1
    rw [mul_one A HV ss,←hCount] at he2
    exact ht.2 (A.B7 _ _ ht.1 he2)
  refine ⟨Y,hn,hCount,merged_shape A HV ss D k q n n' O P S L Y F T B HC hO hS hL hY,
    root_from_merged A HV ss h k C q n' N' O P S L Y hY hNpos hRoot,?_⟩
  intro j hj
  exact row_from_merged A HV ss h k C q n' N' O P S L Y W T B hY j hj (hRows j hj)

#print axioms physical_bit_iff
#print axioms row_from_merged
#print axioms root_from_merged
#print axioms assembled_check
end
end ATG.PaperIPumpingFieldMerge1076
