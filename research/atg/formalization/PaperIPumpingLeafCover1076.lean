import PaperIPumpingMeeting1076
namespace ATG.PaperIPumpingLeafCover1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.RelDFA ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingMeeting1076 ATGPaperIIICNBarePow
open ATG.GuardedResourcePrograms
noncomputable section
set_option maxHeartbeats 2500000

def coverFormula:Formula :=
 let d:=free 0;let N:=free 1;let C:=free 2;let lo:=free 3;let hi:=free 4;let x:=free 5
 (existsN N fun r=>existsN C fun i=>existsN C fun k=>
  and (lt r N) (and (eq (add r d) N)
    (and (spanF C r i k 0) (and (le lo i) (and (le k hi) (and (le i x) (lt x k))))))) 0
def coverEnv {M:Model}(N C lo hi x:M.Num):NEnv M:=push N (push C (push lo (push hi (fun _=>x))))
def Cover (M:Model)(N C lo hi x d:M.Num)(P:M.Str):Prop:=
 ∃ r i k,strict M r N∧M.add r d=N∧Span M C P r i k∧M.le lo i∧M.le k hi∧M.le i x∧strict M x k

theorem cover_sem (M:Model)(N C lo hi x d:M.Num)(P:M.Str):
    Eval M (push d (coverEnv N C lo hi x)) (fun _=>P) coverFormula↔Cover M N C lo hi x d P:=by
  simp only [coverFormula,coverEnv,Cover,spanF,fieldF,Span,Field,pbit,idxM,existsN,le,lt,eq,add,bit,
    PaperI.NativeFormula.and,free,pairE,pairT_model,numeral,evalNatTerm_generic,nv,Eval,evalTerm,push,strict]
  constructor
  · rintro ⟨r,_,i,_,k,_,hr,he,hS,hlo,hhi,hI,hK⟩
    exact ⟨r,i,k,hr,he,hS,hlo,hhi,hI,hK⟩
  · rintro ⟨r,i,k,hr,he,hS,hlo,hhi,hI,hK⟩
    exact ⟨r,hr.1,i,hS.1.1,k,hS.2.1,hr,he,hS,hlo,hhi,hI,hK⟩

variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include F HV ss
variable {q n N:M.Num}{P W T B:M.Str}(HC:Check M q n N P W T B)
include HC

theorem leaf_span_unit {r i k:M.Num}(hr:strict M r N)(hL:Leaf M (capM M q n N) P r)
    (hS:Span M (capM M q n N) P r i k):k=suc M i:=by
  obtain ⟨a,ha,i',hi,k',hk,p,hp,l,hl,t,ht,b,hb,hA,hI,hK,hP,hL',hT,hB,haQ,hIK,hKN,hBranch,_⟩:=HC.2.2.2.2 r hr
  have heB:=field_unique' F HV ss HC hr 6 (by decide) hL ⟨hb,hB⟩
  have heI:=field_unique' F HV ss HC hr 1 (by decide) hS.1 ⟨hi,hI⟩
  have heK:=field_unique' F HV ss HC hr 2 (by decide) hS.2 ⟨hk,hK⟩
  subst b;subst i';subst k'
  rcases hBranch with ⟨_,h,_⟩|⟨he,_⟩
  · exact h
  · exact False.elim ((one_positive F HV ss).2 he)

omit HC in
theorem reverse_index_decrease {a b d e N:M.Num}(hab:strict M a b)(ha:M.add a d=N)(hb:M.add b e=N):
    strict M e d:=by
  by_cases h:M.le d e
  · have h1:=add_strict_right F HV ss a b d hab
    have h2:=add_le_add_left F HV ss _ _ b h
    rw [ha] at h1
    have he:=strict_le_trans F HV ss _ _ _ h1 h2
    rw [hb] at he
    exact False.elim (he.2 rfl)
  · exact ⟨(F.B10 _ _).resolve_right h,fun e=>h (e ▸ le_refl F _)⟩

/-- Every position in any actual source subtree has an actual leaf with
that exact starting index, using bounded least reverse row index. -/
theorem subtree_leaf_cover {r lo hi x:M.Num}(hr:strict M r N)
    (hS:Span M (capM M q n N) P r lo hi)(hx:M.le lo x∧strict M x hi):
    ∃ t,strict M t N∧Leaf M (capM M q n N) P t∧
      Span M (capM M q n N) P t x (suc M x)∧M.le lo x∧M.le (suc M x) hi:=by
  obtain ⟨d,hd⟩:=(le_difference F HV ss _ _).mp hr.1
  have hCov:Cover M N (capM M q n N) lo hi x d P :=
    ⟨r,lo,hi,hr,hd,hS,le_refl F _,le_refl F _,hx.1,hx.2⟩
  obtain ⟨e,he,hE,hMin⟩:=bounded_least M HV (coverEnv N (capM M q n N) lo hi x) (fun _=>P)
    coverFormula d ((cover_sem M _ _ _ _ _ _ _).mpr hCov)
  obtain ⟨t,i,k,ht,hTe,hTS,hlo,hhi,hix,hxk⟩:=(cover_sem M _ _ _ _ _ _ _).mp hE
  rcases leaf_or_fork F HV ss HC ht with hL|⟨i',k',l,r',s,hFork,htL,htR,_,hLS,hRS,_,_⟩
  · have hK:=leaf_span_unit F HV ss HC ht hL hTS
    have hxi:M.le x i:=by rw [hK] at hxk;exact (F.B11 _ _).mpr hxk
    have hEq:=F.B7 _ _ hix hxi
    subst i;subst k
    exact ⟨t,ht,hL,hTS,hlo,hhi⟩
  · have hiE:=field_unique' F HV ss HC ht 1 (by decide) hTS.1 hFork.2.1.1
    have hkE:=field_unique' F HV ss HC ht 2 (by decide) hTS.2 hFork.2.1.2
    subst i';subst k'
    by_cases hxs:strict M x s
    · obtain ⟨e',he'⟩:=(le_difference F HV ss _ _).mp hFork.2.2.2.2.1.1
      have hLt:=reverse_index_decrease F HV ss htL hTe he'
      have hsK:=(span_valid F HV ss HC hFork.2.2.2.2.2.1 hRS).1.1
      have hc:Cover M N (capM M q n N) lo hi x e' P :=
        ⟨l,i,s,hFork.2.2.2.2.1,he',hLS,hlo,le_trans F HV ss _ _ _ hsK hhi,hix,hxs⟩
      exact False.elim (hMin e' hLt ((cover_sem M _ _ _ _ _ _ _).mpr hc))
    · have hsx:M.le s x:=by
        rcases F.B10 x s with h|h
        · by_cases he:x=s
          · exact he ▸ le_refl F _
          · exact False.elim (hxs ⟨h,he⟩)
        · exact h
      obtain ⟨e',he'⟩:=(le_difference F HV ss _ _).mp hFork.2.2.2.2.2.1.1
      have hLt:=reverse_index_decrease F HV ss htR hTe he'
      have hiS:=(span_valid F HV ss HC hFork.2.2.2.2.1 hLS).1.1
      have hc:Cover M N (capM M q n N) lo hi x e' P :=
        ⟨r',s,k,hFork.2.2.2.2.2.1,he',hRS,le_trans F HV ss _ _ _ hlo hiS,hhi,hsx,hxk⟩
      exact False.elim (hMin e' hLt ((cover_sem M _ _ _ _ _ _ _).mpr hc))

#print axioms cover_sem
#print axioms leaf_span_unit
#print axioms reverse_index_decrease
#print axioms subtree_leaf_cover
end
end ATG.PaperIPumpingLeafCover1076
