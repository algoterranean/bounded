import PaperIPumpingLargerSpan1075
namespace ATG.PaperIPumpingLarger1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingSpan1073 ATGPaperIIICNBarePow
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def LargerRun (M : Model) (q n N h : M.Num) (P R : M.Str) : Prop :=
  row M N M.zero M.zero R∧(∀ i,M.le i h→OneHot M N i R)∧
  ∀ i u v,strict M i h→strict M u N→strict M v N→ row M N i u R→ row M N (suc M i) v R→
    Larger M (capM M q n N) N P u v

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (H : Check M q n N P W T B)
include H

theorem larger_run_exists (R : RUN M) (h : M.Num) :
    ∃ D J : M.Str,RunI M N M.zero h D D J (fun _=>False)∧
      LargerRun M q n N h P J := by
  obtain ⟨D,hD,hRows⟩:=larger_graph F HV S H
  obtain ⟨A,hA,hABits⟩:=comprehension_of_satisfies M HV .falsum (fun _=>N) S M.zero
  have hBlank:∀ i,¬M.bit i A:=by
    intro i hB
    have hL:=strict_le_trans F HV S _ _ _ (F.L1 _ _ hB) hA
    exact hL.2 (F.B7 _ _ hL.1 (F.B9 _))
  have hOH:∀ j,strict M j N→OneHot M N j D:=by
    intro j hj
    obtain ⟨v,hv,hV⟩:=larger_total F HV S H hj
    exact ⟨v,hv,(hRows _ _ hj hv).mpr hV,fun w hw hW=>
      larger_unique F HV S H hj ((hRows _ _ hj hw).mp hW) hV⟩
  have hValid:Valid M N M.zero D D A:=⟨nodes_positive F HV S H,hD,hD,le_trans F HV S _ _ _ hA (F.B9 _),fun j hj=>⟨hOH _ hj,hOH _ hj⟩⟩
  obtain ⟨J,hJ⟩:=R N M.zero D D A hValid h A (le_trans F HV S _ _ _ hA (F.B9 _))
  have hRun:RunI M N M.zero h D D J (fun _=>False):=
    ⟨hJ.1,hJ.2.1,hJ.2.2.1,fun i hi u hu v hv hU hV=>
      ⟨False.elim,fun _=>(hJ.2.2.2 _ hi _ hu _ hv hU hV).2 (hBlank _)⟩⟩
  exact ⟨D,J,hRun,hRun.2.1,hRun.2.2.1,fun i u v hi hu hv hU hV=>
    (hRows _ _ hu hv).mp ((hRun.2.2.2 _ hi _ hu _ hv hU hV).2 (fun h=>h))⟩

def At (M : Model) (q n N : M.Num) (P R : M.Str) (i j d : M.Num) : Prop :=
  strict M j N∧row M N i j R∧SpanLen M (capM M q n N) P j d

theorem at_exists {h i : M.Num} {R : M.Str}
    (L:LargerRun M q n N h P R) (hi:M.le i h) :
    ∃ j d,At M q n N P R i j d∧strict M M.zero d∧M.le d n := by
  obtain ⟨j,hj,hJ,_⟩:=L.2.1 i hi
  obtain ⟨d,hd,hdn,hD⟩:=span_len_exists F HV S H hj
  exact ⟨j,d,⟨hj,hJ,hD⟩,hd,hdn⟩

theorem at_unique {h i j k d e : M.Num} {R : M.Str}
    (L:LargerRun M q n N h P R) (hi:M.le i h)
    (hA:At M q n N P R i j d) (hB:At M q n N P R i k e) : j=k∧d=e := by
  have he:=oneHot_equal (L.2.1 _ hi) hA.1 hB.1 hA.2.1 hB.2.1
  subst k
  exact ⟨rfl,span_len_unique F HV S H hA.1 hA.2.2 hB.2.2⟩

theorem at_positive {h i j d : M.Num} {R : M.Str}
    (L:LargerRun M q n N h P R) (hi:M.le i h) (hA:At M q n N P R i j d) :
    strict M M.zero d∧M.le d n := by
  obtain ⟨k,e,hB,he,hen⟩:=at_exists F HV S H L hi
  have hEq:=(at_unique F HV S H L hi hA hB).2
  exact hEq.symm ▸ ⟨he,hen⟩

theorem at_root {h : M.Num} {R : M.Str} (L:LargerRun M q n N h P R) :
    At M q n N P R M.zero M.zero n :=
  ⟨nodes_positive F HV S H,L.1,root_len F HV S H⟩

theorem at_step {h i j v d e : M.Num} {R : M.Str}
    (L:LargerRun M q n N h P R) (hi:strict M i h)
    (hA:At M q n N P R i j d) (hB:At M q n N P R (suc M i) v e) :
    (v=j∧d=M.one∧e=d)∨(strict M j v∧strict M e d∧M.le d (M.add e e)∧
      Field M (capM M q n N) P v 3 j) :=
  larger_span_progress F HV S H hA.1 hB.1
    (L.2.2 _ _ _ hi hA.1 hB.1 hA.2.1 hB.2.1) hA.2.2 hB.2.2

#print axioms larger_run_exists
#print axioms at_exists
#print axioms at_unique
#print axioms at_positive
#print axioms at_root
#print axioms at_step
end
end ATG.PaperIPumpingLarger1075
