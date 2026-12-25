import PaperIPumpingRegion1076
import PaperIPumpingLaminar1076

namespace ATG.PaperIPumpingInterval1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow PaperI.RelDFA
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingContextShift1075
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingCopyOrigin1075
open ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
open ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingPartition1075 ATG.PaperIPumpingLaminar1076

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss
variable {q n N:M.Num}{P W T B:M.Str}(HC:Check M q n N P W T B)
include HC

theorem inside_span_iff (r a h lo hi:M.Num)(hr:strict M r N)
    (HS:Span M (capM M q n N) P r a h):
    Inside M (capM M q n N) P lo hi r↔M.le lo a∧M.le h hi:=by
  constructor
  · rintro ⟨i,b,H,hl,hh⟩
    have e1:=field_unique' A HV ss HC hr 1 (by decide) H.1 HS.1
    have e2:=field_unique' A HV ss HC hr 2 (by decide) H.2 HS.2
    exact ⟨e1 ▸ hl,e2 ▸ hh⟩
  · intro H;exact ⟨a,h,HS,H⟩

theorem region_of_origin (R:RUN M)(D:Masks M N)(k u v x y z outer inner:M.Num)
    (hN:n=M.add (last M u v x y) z)
    (ho:strict M outer N)(hi:strict M inner N)
    (hOuter:Span M (capM M q n N) P outer u (last M u v x y))
    (hInner:Span M (capM M q n N) P inner (first M u v) (mid M u v x))
    (hOut:∀ r,strict M r N→(M.bit r D.out.X↔Outside M (capM M q n N) P u (last M u v x y) r))
    (hCtx:∀ r,strict M r N→(M.bit r D.ctx.X↔Middle M (capM M q n N) P u (last M u v x y) (first M u v) (mid M u v x) r))
    (hInn:∀ r,strict M r N→(M.bit r D.inn.X↔Inside M (capM M q n N) P (first M u v) (mid M u v x) r))
    (t tag j r a h:M.Num)(H:Origin M D k t tag j r)(hSpan:Span M (capM M q n N) P r a h):
    Region M k u v x y z tag j a h:=by
  rcases H with ⟨rfl,_,hr,_⟩|⟨rfl,⟨hj,hr⟩,_⟩|⟨rfl,_,hr,_⟩
  · obtain ⟨hStrict,hBound⟩:=span_valid A HV ss HC hr.1 hSpan
    have hnot:¬(M.le u a∧M.le h (last M u v x y)):=fun h=>
      (hOut r hr.1).mp hr.2 ((inside_span_iff A HV ss HC _ _ _ _ _ hr.1 hSpan).mpr h)
    have hl:=laminar A HV ss HC R r outer a h u (last M u v x y) hr.1 ho hSpan hOuter
    apply outside_region A HV ss _ _ _ _ _ _ _ _ _ hStrict (hN ▸ hBound)
    rcases hl with hl|hl|hl|hl
    · exact Or.inl hl
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr hl)
    · exact False.elim (hnot hl)
  · obtain ⟨hStrict,hBound⟩:=span_valid A HV ss HC hr.1 hSpan
    obtain ⟨hInside,hNotInside⟩:=(hCtx r hr.1).mp hr.2
    have hIn:=(inside_span_iff A HV ss HC _ _ _ _ _ hr.1 hSpan).mp hInside
    have hnot:¬(M.le (first M u v) a∧M.le h (mid M u v x)):=fun h=>
      hNotInside ((inside_span_iff A HV ss HC _ _ _ _ _ hr.1 hSpan).mpr h)
    have hl:=laminar A HV ss HC R r inner a h (first M u v) (mid M u v x) hr.1 hi hSpan hInner
    apply context_region A HV ss _ _ _ _ _ _ _ _ _ hj hStrict hIn.1 hIn.2
    rcases hl with hl|hl|hl|hl
    · exact Or.inl hl
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr hl)
    · exact False.elim (hnot hl)
  · obtain ⟨hStrict,hBound⟩:=span_valid A HV ss HC hr.1 hSpan
    have hIn:=(inside_span_iff A HV ss HC _ _ _ _ _ hr.1 hSpan).mp ((hInn r hr.1).mp hr.2)
    exact inner_region A HV ss _ _ _ _ _ _ _ _ _ hStrict hIn.1 hIn.2

#print axioms inside_span_iff
#print axioms region_of_origin
end ATG.PaperIPumpingInterval1076
