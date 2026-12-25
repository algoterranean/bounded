import PaperIPumpingMergeSemantics1076
import PaperIPumpingSpanTableActual1076
import PaperIPumpingPlacementExists1076
import PaperIPumpingPlacementExists1076

namespace ATG.PaperIPumpingFieldMerge1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow ATGPaperIIIModEntail
open ATG.GuardedResourcePrograms
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingInterval1076
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingSpan1073
open ATG.PaperIPumpingCopyDense1075 ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyOrigin1075
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def ActualSpanTable (M:Model)(k u v x y z C h N:M.Num)(P O S:M.Str):Prop:=
  ∀ address,M.bit address S↔SpanDesired M k u v x y z C h N address P O

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem actual_span (k u v x y z C h N:M.Num)(P O:M.Str):
    ∃ S:M.Str,ActualSpanTable M k u v x y z C h N P O S:=
  actual_span_table A HV ss k u v x y z C h N P O

theorem span_field_exact {h q n:M.Num}{P F T B:M.Str}(HC:Check M q n h P F T B)
    (D:Masks M h)(k u v x y z N t tag j r a e a' e':M.Num)(O S:M.Str)
    (hx:strict M M.zero x)(hO:OriginTable M D k O)
    (hS:ActualSpanTable M k u v x y z (capM M q n h) h N P O S)
    (ht:strict M t N)(horig:M.bit (originIdx M t tag j r) O)
    (hOld:Span M (capM M q n h) P r a e)
    (hPl:Placement M k u v x y z tag j a e a' e'):
    (∀ w:M.Num,pbit M S t 1 w↔w=a') ∧ (∀ w:M.Num,pbit M S t 2 w↔w=e'):=by
  have hh:=(hO _ _ _ _).mp horig
  have hBound:=placement_bounds A HV ss k u v x y z tag j a e a' e' hx (span_valid A HV ss HC hh.2.2.2.1 hOld).1 hPl
  have ha':M.le a' (RepLength M k u v x y z):=le_trans A HV ss _ _ _ hBound.1.1 hBound.2
  have hb1:pbit M S t 1 a':=(hS _).mpr ⟨t,ht.1,tag,hh.2.1,j,hh.2.2.1,r,hh.2.2.2.1.1,a,hOld.1.1,e,hOld.2.1,
     a',ha',e',hBound.2,ht,hh.2.2.2.1,horig,hOld.1.2,hOld.2.2,Or.inl rfl,hPl⟩
  have hb2:pbit M S t 2 e':=(hS _).mpr ⟨t,ht.1,tag,hh.2.1,j,hh.2.2.1,r,hh.2.2.2.1.1,a,hOld.1.1,e,hOld.2.1,
     a',ha',e',hBound.2,ht,hh.2.2.2.1,horig,hOld.1.2,hOld.2.2,Or.inr rfl,hPl⟩
  have recover(t' tag' j' r' ap ep ap' ep':M.Num)
      (Horig:M.bit (originIdx M t tag' j' r') O)
      (ha:M.le ap (capM M q n h))(he:M.le ep (capM M q n h))
      (hA:pbit M P r' 1 ap)(hE:pbit M P r' 2 ep)
      (Hpl:Placement M k u v x y z tag' j' ap ep ap' ep'):
      ap'=a'∧ep'=e':=by
    have heq:=origin_unique A HV ss D k t tag j r tag' j' r'
      hh.2.2.2.2 ((hO _ _ _ _).mp Horig).2.2.2.2
    obtain ⟨hTag,hJ,hR⟩:=heq
    subst tag';subst j';subst r'
    have haEq:=field_unique' A HV ss HC hh.2.2.2.1 1 (by decide) ⟨ha,hA⟩ hOld.1
    have heEq:=field_unique' A HV ss HC hh.2.2.2.1 2 (by decide) ⟨he,hE⟩ hOld.2
    subst ap;subst ep
    exact placement_unique A HV ss k u v x y z tag j a e ap' ep' a' e' hx Hpl hPl
  have h12:nv M 1≠nv M 2:=nv_ne A 1 2 (by decide)
  constructor
  · intro w
    constructor
    · intro hb
      obtain ⟨t',ht',tag',hTag,j',hj,r',hr,ap,ha,ep,he,ap',h1,ep',h2,hts,hrs,hOrig,hA,hE,hAddr,hpl⟩:=(hS _).mp hb
      rcases hAddr with hEq|hEq
      · obtain ⟨hI,hW⟩:=pairM_injective A HV ss _ _ _ _ hEq
        obtain ⟨heT,_⟩:=pairM_injective A HV ss _ _ _ _ hI
        subst t'
        exact hW.trans (recover t tag' j' r' ap ep ap' ep' hOrig ha he hA hE hpl).1
      · obtain ⟨hI,_⟩:=pairM_injective A HV ss _ _ _ _ hEq
        exact False.elim (h12 (pairM_injective A HV ss _ _ _ _ hI).2)
    · rintro rfl;exact hb1
  · intro w
    constructor
    · intro hb
      obtain ⟨t',ht',tag',hTag,j',hj,r',hr,ap,ha,ep,he,ap',h1,ep',h2,hts,hrs,hOrig,hA,hE,hAddr,hpl⟩:=(hS _).mp hb
      rcases hAddr with hEq|hEq
      · obtain ⟨hI,_⟩:=pairM_injective A HV ss _ _ _ _ hEq
        exact False.elim (h12 (pairM_injective A HV ss _ _ _ _ hI).2.symm)
      · obtain ⟨hI,hW⟩:=pairM_injective A HV ss _ _ _ _ hEq
        obtain ⟨heT,_⟩:=pairM_injective A HV ss _ _ _ _ hI
        subst t'
        exact hW.trans (recover t tag' j' r' ap ep ap' ep' hOrig ha he hA hE hpl).2
    · rintro rfl;exact hb2

theorem actual_span_shape {h q n:M.Num}{P F T B:M.Str}(HC:Check M q n h P F T B)
    (D:Masks M h)(k u v x y z:M.Num)(O S:M.Str)
    (hx:strict M M.zero x)(hO:OriginTable M D k O)
    (hS:ActualSpanTable M k u v x y z (capM M q n h) h (copySize M D.out.total D.ctx.total D.inn.total k) P O S)
    (hRegion:∀ t tag j r a e,M.bit (originIdx M t tag j r) O→
      Span M (capM M q n h) P r a e→Region M k u v x y z tag j a e):
    SpanFields M (copySize M D.out.total D.ctx.total D.inn.total k)
      (capM M q (RepLength M k u v x y z) (copySize M D.out.total D.ctx.total D.inn.total k)) S:=by
  let N:=copySize M D.out.total D.ctx.total D.inn.total k
  let C:=capM M q (RepLength M k u v x y z) N
  have hfields(t:M.Num)(ht:strict M t N):
      ∃ a' e',M.le a' C∧M.le e' C∧(∀ w,pbit M S t 1 w↔w=a')∧(∀ w,pbit M S t 2 w↔w=e'):=by
    obtain ⟨tag,j,r,ho,hr⟩:=origin_bit_exists A HV ss D k t O hO ht
    obtain ⟨a,e,hOld,hi,_⟩:=span_exists A HV ss HC hr
    obtain ⟨a',e',hPl⟩:=placement_create A HV ss k u v x y z tag j a e (hRegion t tag j r a e ho hOld)
    have hBound:=placement_bounds A HV ss k u v x y z tag j a e a' e' hx hi hPl
    have hC:= (span_bounds M HV ss q (RepLength M k u v x y z) N).1
    exact ⟨a',e',le_trans A HV ss _ _ _ hBound.1.1 (le_trans A HV ss _ _ _ hBound.2 hC),
      le_trans A HV ss _ _ _ hBound.2 hC,span_field_exact A HV ss HC D k u v x y z N t tag j r a e a' e' O S hx hO hS ht ho hOld hPl⟩
  constructor
  · intro t ht
    obtain ⟨a,e,ha,he,h1,h2⟩:=hfields t ht
    exact ⟨a,ha,fun w _=>h1 w⟩
  · intro t ht
    obtain ⟨a,e,ha,he,h1,h2⟩:=hfields t ht
    exact ⟨e,he,fun w _=>h2 w⟩

#print axioms actual_span
#print axioms span_field_exact
#print axioms actual_span_shape
end
end ATG.PaperIPumpingFieldMerge1076
