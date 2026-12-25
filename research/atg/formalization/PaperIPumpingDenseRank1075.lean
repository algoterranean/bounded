import PaperIDFACountSegment

/-! Dense rank of a supplied genuine prefix-count array, using only bounded
old-language V0 induction. No additional count totality is assumed. -/
namespace PaperI.DenseRank1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 2500000

def Dense (M:Model)(h t: M.Num)(X C:M.Str):Prop:=
  ∀ v,CountAt M h t v C→
    (∀ r u,M.le r t→CountAt M h r u C→
      M.le u v ∧ (strict M r t→M.bit r X→strict M u v)) ∧
    (∀ u,strict M u v→∃ r,strict M r t∧M.bit r X∧CountAt M h r u C)

def denseFormula : Formula :=
  let t:=free 0
  let h:=free 1
  (all h fun v=>imp (atRow (succ h) t v 1)
    (PaperI.NativeFormula.and
      (all t fun r=>all h fun u=>imp (atRow (succ h) r u 1)
        (PaperI.NativeFormula.and (le u v)
          (imp (lt r t) (imp (bit r 0) (lt u v)))))
      (all h fun u=>imp (lt u v)
        (existsN t fun r=>PaperI.NativeFormula.and (lt r t)
          (PaperI.NativeFormula.and (bit r 0) (atRow (succ h) r u 1)))))) 0

theorem dense_sem (M:Model)(F:BasicFacts M)(B:Satisfies M V0.Axiom)(S:SEnv M)
    (h t:M.Num)(X C:M.Str):
    Eval M (push t (fun _=>h)) (pairEnv X C) denseFormula↔Dense M h t X C:=by
  simp only [denseFormula,Dense,all,imp,atRow,addr,free,succ,one,mul,add,bit,
    PaperI.NativeFormula.and,lt,le,existsN,Eval,evalTerm,push,pairEnv,if_true,if_false,
    Nat.one_ne_zero,row,suc,CountAt,strict]
  constructor
  · intro H v hv
    have hV: M.le v h:=(F.B11 _ _).mpr hv.1
    obtain ⟨hm,hs⟩:=H v hV hv.2
    refine ⟨fun r u hr hu=>hm r hr u ((F.B11 _ _).mpr hu.1) hu.2,?_⟩
    intro u hu
    have huh:=le_trans F B S _ _ _ hu.1 hV
    obtain ⟨r,hr,hlt,hB,hU⟩:=hs u huh hu
    exact ⟨r,hlt,hB,(F.B11 _ _).mp huh,hU⟩
  · intro H v hv hvR
    obtain ⟨hm,hs⟩:=H v ⟨(F.B11 _ _).mp hv,hvR⟩
    refine ⟨fun r hr u hu hU=>hm r u hr ⟨(F.B11 _ _).mp hu,hU⟩,?_⟩
    intro u hu hlt
    obtain ⟨r,hr,hX,hrU⟩:=hs u hlt
    exact ⟨r,hr.1,hr,hX,hrU.2⟩

variable {M:Model}(F:BasicFacts M)(B:Satisfies M V0.Axiom)(S:SEnv M)
include F B S

theorem dense_prefix {h t:M.Num}{X C:M.Str}(HC:CountRows M h X C)(ht:M.le t h):
    Dense M h t X C:=by
  apply (dense_sem M F B S h t X C).mp
  apply bounded_induction F B denseFormula (fun _=>h) (pairEnv X C) t
  · apply (dense_sem M F B S h M.zero X C).mpr
    intro v hv
    have hV:v=M.zero:=count_unique F B S HC (F.B9 _) hv
      ⟨(F.B11 _ _).mp (F.B9 _),HC.2.1⟩
    refine ⟨?_,?_⟩
    · intro r u hr hu
      have hR:r=M.zero:=F.B7 _ _ hr (F.B9 _)
      have hU:u=v:=count_unique F B S HC (F.B9 _) (hR ▸ hu) hv
      exact ⟨hU ▸ le_refl F _,fun hlt _=>False.elim (hlt.2 hR)⟩
    · intro u hu
      rw [hV] at hu
      exact False.elim (hu.2 (F.B7 _ _ hu.1 (F.B9 _)))
  · intro i hi hIH
    apply (dense_sem M F B S h (suc M i) X C).mpr
    have hiH:=strict_le_trans F B S _ _ _ hi ht
    have hsH:=suc_le_of_strict F _ _ hiH
    obtain ⟨v,hv⟩:=count_exists F B S HC hiH.1
    obtain ⟨hm,hSurj⟩:=(dense_sem M F B S h i X C).mp hIH v hv
    intro w hw
    have hStep:=count_step F B S HC hiH hv hw
    have hVW:M.le v w:=by
      by_cases hb:M.bit i X
      · rw [hStep.1 hb];exact le_suc F _ _ (le_refl F _)
      · rw [hStep.2 hb];exact le_refl F _
    refine ⟨?_,?_⟩
    · intro r u hr hu
      rcases (le_suc_split F _ _).mp hr with hri|he
      · obtain ⟨huv,hstrict⟩:=hm r u hri hu
        refine ⟨le_trans F B S _ _ _ huv hVW,?_⟩
        intro hlt hb
        by_cases hei:r=i
        · subst r
          have hUV:=count_unique F B S HC hiH.1 hu hv
          rw [hUV,hStep.1 hb]
          exact (F.B11 _ _).mp (le_refl F _)
        · exact strict_le_trans F B S _ _ _ (hstrict ⟨hri,hei⟩ hb) hVW
      · subst r
        have heq:=count_unique F B S HC hsH hu hw
        exact ⟨heq ▸ le_refl F _,fun hlt _=>False.elim (hlt.2 rfl)⟩
    · intro u hu
      by_cases hb:M.bit i X
      · rw [hStep.1 hb] at hu
        have huv:M.le u v:=(F.B11 _ _).mpr hu
        by_cases he:u=v
        · exact ⟨i,(F.B11 _ _).mp (le_refl F _),hb,he ▸ hv⟩
        · obtain ⟨r,hr,hb',hR⟩:=hSurj u ⟨huv,he⟩
          exact ⟨r,strict_le_trans F B S _ _ _ hr (le_suc F _ _ (le_refl F _)),hb',hR⟩
      · rw [hStep.2 hb] at hu
        obtain ⟨r,hr,hb',hR⟩:=hSurj u hu
        exact ⟨r,strict_le_trans F B S _ _ _ hr (le_suc F _ _ (le_refl F _)),hb',hR⟩

/-- Public dense, monotone rank, with actual active-row bit. -/
theorem active_rank_lt {h i j u v:M.Num}{X C:M.Str}(HC:CountRows M h X C)
    (hj:M.le j h)(hi:strict M i j)(hX:M.bit i X)
    (hu:CountAt M h i u C)(hv:CountAt M h j v C):
    strict M u v :=
  ((dense_prefix F B S HC hj v hv).1 i u hi.1 hu).2 hi hX

theorem rank_surjective {h t v u:M.Num}{X C:M.Str}(HC:CountRows M h X C)
    (ht:M.le t h)(hv:CountAt M h t v C)(hu:strict M u v):
    ∃ r,strict M r t∧M.bit r X∧CountAt M h r u C :=
  (dense_prefix F B S HC ht v hv).2 u hu

theorem active_rank_order_iff {h i j u v:M.Num}{X C:M.Str}(HC:CountRows M h X C)
    (hi:M.le i h)(hj:M.le j h)(hXi:M.bit i X)(hXj:M.bit j X)
    (hu:CountAt M h i u C)(hv:CountAt M h j v C):
    strict M i j↔strict M u v:=by
  refine ⟨fun hij=>active_rank_lt F B S HC hj hij hXi hu hv,?_⟩
  intro huv
  by_cases he:i=j
  · subst j
    exact False.elim (huv.2 (count_unique F B S HC hi hu hv))
  · rcases F.B10 i j with hij|hji
    · exact ⟨hij,he⟩
    · have h:=active_rank_lt F B S HC hi ⟨hji,Ne.symm he⟩ hXj hv hu
      exact False.elim (huv.2 (F.B7 _ _ huv.1 h.1))

theorem active_rank_injective {h i j u v:M.Num}{X C:M.Str}(HC:CountRows M h X C)
    (hi:M.le i h)(hj:M.le j h)(hXi:M.bit i X)(hXj:M.bit j X)
    (hu:CountAt M h i u C)(hv:CountAt M h j v C)(he:u=v):i=j:=by
  by_contra hn
  rcases F.B10 i j with hij|hji
  · exact ((active_rank_order_iff F B S HC hi hj hXi hXj hu hv).mp ⟨hij,hn⟩).2 he
  · exact ((active_rank_order_iff F B S HC hj hi hXj hXi hv hu).mp ⟨hji,Ne.symm hn⟩).2 he.symm

#print axioms dense_sem
#print axioms dense_prefix
#print axioms active_rank_lt
#print axioms rank_surjective
#print axioms active_rank_order_iff
#print axioms active_rank_injective
end
end PaperI.DenseRank1075
