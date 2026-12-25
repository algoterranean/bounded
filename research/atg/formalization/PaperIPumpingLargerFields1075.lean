import PaperIPumpingPowerPHP1074
import PaperIPumpingSpan1073
namespace ATG.PaperIPumpingLarger1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingSpan1073
open ATGPaperIIICNBarePow
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def Field (M : Model) (C : M.Num) (P : M.Str) (j : M.Num) (k : Nat) (v : M.Num) : Prop :=
  M.le v C∧pbit M P j k v
def Span (M : Model) (C : M.Num) (P : M.Str) (j i k : M.Num) : Prop :=
  Field M C P j 1 i∧Field M C P j 2 k
def Label (M : Model) (C : M.Num) (P : M.Str) (j a : M.Num) : Prop :=
  Field M C P j 0 a
def SpanLen (M : Model) (C : M.Num) (P : M.Str) (j d : M.Num) : Prop :=
  ∃ i k,Span M C P j i k∧M.add i d=k

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (H : Check M q n N P W T B)
include H

theorem field_unique' {j a b : M.Num} (hj:strict M j N) (f : Nat) (hf:f≤6)
    (ha:Field M (capM M q n N) P j f a) (hb:Field M (capM M q n N) P j f b) : a=b :=
  field_unique M HV S q n N P H.2.2.1 j hj f hf a b ha.1 hb.1 ha.2 hb.2

theorem span_exists {j : M.Num} (hj:strict M j N) :
    ∃ i k,Span M (capM M q n N) P j i k∧strict M i k∧M.le k n := by
  obtain ⟨a,ha,i,hi,k,hk,p,hp,l,hl,r,hr,b,hb,hA,hI,hK,hP,hL,hR,hB,haQ,hIK,hKN,_⟩:=H.2.2.2.2 j hj
  exact ⟨i,k,⟨⟨hi,hI⟩,⟨hk,hK⟩⟩,hIK,hKN⟩

theorem span_valid {j i k : M.Num} (hj:strict M j N) (hS:Span M (capM M q n N) P j i k) :
    strict M i k∧M.le k n := by
  obtain ⟨i',k',hS',hIK,hKN⟩:=span_exists F HV S H hj
  have heI:=field_unique' F HV S H hj 1 (by decide) hS.1 hS'.1
  have heK:=field_unique' F HV S H hj 2 (by decide) hS.2 hS'.2
  exact ⟨heI.symm ▸ heK.symm ▸ hIK,heK.symm ▸ hKN⟩

theorem label_exists {j : M.Num} (hj:strict M j N) :
    ∃ a,strict M a q∧Label M (capM M q n N) P j a := by
  obtain ⟨a,ha,i,hi,k,hk,p,hp,l,hl,r,hr,b,hb,hA,hI,hK,hP,hL,hR,hB,haQ,hIK,hKN,_⟩:=H.2.2.2.2 j hj
  exact ⟨a,haQ,ha,hA⟩

theorem span_len_exists {j : M.Num} (hj:strict M j N) :
    ∃ d,strict M M.zero d∧M.le d n∧SpanLen M (capM M q n N) P j d := by
  obtain ⟨i,k,hS,hIK,hKN⟩:=span_exists F HV S H hj
  obtain ⟨d,hd⟩:=(le_difference F HV S _ _).mp hIK.1
  have hd0:strict M M.zero d:=by
    refine ⟨F.B9 _,?_⟩
    intro hz
    rw [←hz,F.B3] at hd
    exact hIK.2 hd
  have hdk:M.le d k:=by
    rw [←hd,add_comm F HV S];exact F.B8 _ _
  exact ⟨d,hd0,le_trans F HV S _ _ _ hdk hKN,i,k,hS,hd⟩

theorem span_len_unique {j d e : M.Num} (hj:strict M j N)
    (hD:SpanLen M (capM M q n N) P j d) (hE:SpanLen M (capM M q n N) P j e) : d=e := by
  obtain ⟨i,k,hS,he⟩:=hD
  obtain ⟨i',k',hS',he'⟩:=hE
  have hI:=field_unique' F HV S H hj 1 (by decide) hS.1 hS'.1
  have hK:=field_unique' F HV S H hj 2 (by decide) hS.2 hS'.2
  subst i';subst k'
  exact add_cancel_left F HV S _ _ _ (he.trans he'.symm)

theorem nodes_positive : strict M M.zero N := by
  refine ⟨F.B9 _,?_⟩
  intro he
  have hn:=one_le_positive F HV S n H.1
  have hTwo: strict M M.one (nv M 2) := by rw [←nv_one F HV S];exact nv_strict F 1 2 (by decide)
  have hN:=H.2.1
  rw [←he,show suc M M.zero=M.one from nv_one F HV S] at hN
  have h:=mul_mono_left F HV S M.one n (nv M 2) hn
  rw [mul_one F HV S,←hN] at h
  exact hTwo.2 (F.B7 _ _ hTwo.1 h)

theorem root_span : Span M (capM M q n N) P M.zero M.zero n := by
  exact ⟨⟨F.B9 _,H.2.2.2.1.2.1⟩,⟨(span_bounds M HV S q n N).1,H.2.2.2.1.2.2.1⟩⟩

theorem root_len : SpanLen M (capM M q n N) P M.zero n :=
  ⟨M.zero,n,root_span F HV S H,zero_add F HV S _⟩

#print axioms field_unique'
#print axioms span_exists
#print axioms span_valid
#print axioms label_exists
#print axioms span_len_exists
#print axioms span_len_unique
#print axioms nodes_positive
#print axioms root_span
#print axioms root_len
end
end ATG.PaperIPumpingLarger1075
