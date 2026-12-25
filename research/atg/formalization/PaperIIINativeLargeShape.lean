import PaperIIINativeLargeFields
import PaperIIINativePackedLocal

namespace ATGPaperIIINativeLargeHostProjection
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanRank
open ATGPaperIIINativeSelector ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
open ATGPaperIIINativeIteration
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem large_shape (M : Model) (HV : Satisfies M V0.Axiom) (q : Nat) (ns nl T i : M.Num) (Ws Wl : M.Str)
    (hn:M.le ns nl) (hi:M.le i T) (H : LargeProjection M q ns nl T Ws Wl)
    (HS : LocalShape M (nv M q) ns T i (RowRead M (nv M q) (nv M (width q)) ns T Ws i)) :
    LocalShape M (nv M q) nl T i (RowRead M (nv M q) (nv M (width q)) nl T Wl i) := by
  let s : SEnv M:=fun _=>Ws
  let BF:=basic_facts M HV s
  let Q:=nv M q
  let b:=nv M (width q)
  have hc (f : Field M) (hf:Well M Q ns T f) := H.common i hi f hf
  obtain ⟨⟨c,hcB,hC⟩,⟨h,hh,hH⟩,hW,⟨l,hl,⟨hlT,hL⟩,hOut⟩⟩:=HS
  refine ⟨⟨c,hcB,?_⟩,⟨h,le_trans BF HV s _ _ _ hh (suc_le_suc BF _ _ hn),?_⟩,?_,
    ⟨l,hl,⟨hlT,?_⟩,?_⟩⟩
  · intro j hj
    have he:=hC j hj
    rw [zero_add BF HV s] at he ⊢
    exact (hc (.state j) hj).trans he
  · intro j hj
    by_cases hjs:M.le j (suc M ns)
    · exact (hc (.input j) hjs).trans (hH j hjs)
    · have he:strict M (suc M ns) j := by
        rcases BF.B10 (suc M ns) j with h|h
        · exact ⟨h,fun e=>hjs (e ▸ le_refl BF _)⟩
        · exact False.elim (hjs h)
      have hne:j≠h:=fun e=>hjs (e.symm ▸ hh)
      exact ⟨fun hb=>False.elim (H.extra i hi j hj he hb),fun e=>False.elim (hne e)⟩
  · intro t ht
    obtain ⟨⟨j,hji,hjT,hJ⟩,hCell⟩:=hW t ht
    have ht' : M.le t M.one := by
      rw [←nv_one BF HV s];exact (BF.B11 _ _).mpr ht
    refine ⟨⟨j,hji,hjT,?_⟩,?_⟩
    · intro x hx
      rw [head_add BF HV s]
      have hh := hJ x hx
      rw [head_add BF HV s] at hh
      exact (hc (.head t x) ⟨ht',hx⟩).trans hh
    · intro x hx
      obtain ⟨a,ha,hA⟩:=hCell x hx
      have H0:=hc (.cell t x M.zero) ⟨ht',hx,BF.B9 _⟩
      have H1:=hc (.cell t x M.one) ⟨ht',hx,le_refl BF _⟩
      simp only [addr,BF.B3] at H0
      change (RowRead M Q b nl T Wl i (suc M (cellCol M Q nl T t x)) ↔
        RowRead M Q b ns T Ws i (suc M (cellCol M Q ns T t x))) at H1
      refine ⟨a,ha,?_⟩
      unfold PairRead at *
      rw [H0,H1]
      exact hA
  · intro j hj
    exact (hc (.outLen j) hj).trans (hL j hj)
  · intro j hj hlj hb
    exact hOut j hj hlj ((hc (.outBit j) hj).mp hb)

theorem initial_truth_field (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q n T : M.Num) (f : Field M) (hf:Well M q n T f) :
    nativeInitTruth M q n T (addr M q n T f) ↔
      f=.state M.zero ∨ f=.input M.zero ∨ f=.head M.zero M.zero ∨
        f=.head M.one M.zero ∨ f=.outLen M.zero := by
  let BF:=basic_facts M HV s
  constructor
  · intro h
    rcases h with h|h|h|h|h
    · exact Or.inl (field_injective BF HV s q n T f (.state M.zero) hf (BF.B9 _) h)
    · exact Or.inr (Or.inl (field_injective BF HV s q n T f (.input M.zero) hf (BF.B9 _) h))
    · exact Or.inr (Or.inr (Or.inl (field_injective BF HV s q n T f (.head M.zero M.zero) hf ⟨BF.B9 _,BF.B9 _⟩ h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (field_injective BF HV s q n T f (.head M.one M.zero) hf ⟨le_refl BF _,BF.B9 _⟩ h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (field_injective BF HV s q n T f (.outLen M.zero) hf (BF.B9 _) h))))
  · rintro (rfl|rfl|rfl|rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem old_or_extra_field (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q ns nl T : M.Num) (f : Field M) (hf:Well M q nl T f) :
    Well M q ns T f ∨ ∃ h,f=.input h ∧ M.le h (suc M nl) ∧ strict M (suc M ns) h := by
  let BF:=basic_facts M HV s
  cases f <;> try exact Or.inl hf
  case input h =>
    by_cases old:M.le h (suc M ns)
    · exact Or.inl old
    · have he:strict M (suc M ns) h := by
        rcases BF.B10 (suc M ns) h with he|he
        · exact ⟨he,fun e=>old (e ▸ le_refl BF _)⟩
        · exact False.elim (old he)
      exact Or.inr ⟨h,rfl,hf,he⟩

theorem large_init (M : Model) (HV : Satisfies M V0.Axiom) (q : Nat) (ns nl T : M.Num) (Ws Wl : M.Str)
    (hn:M.le ns nl) (H : LargeProjection M q ns nl T Ws Wl)
    (HI : ∀ f,Well M (nv M q) ns T f→
      (RowRead M (nv M q) (nv M (width q)) ns T Ws M.zero (addr M (nv M q) ns T f) ↔
        nativeInitTruth M (nv M q) ns T (addr M (nv M q) ns T f))) :
    ∀ f,Well M (nv M q) nl T f→
      (RowRead M (nv M q) (nv M (width q)) nl T Wl M.zero (addr M (nv M q) nl T f) ↔
        nativeInitTruth M (nv M q) nl T (addr M (nv M q) nl T f)) := by
  let s : SEnv M:=fun _=>Ws
  let BF:=basic_facts M HV s
  intro f hf
  rcases old_or_extra_field M HV s _ _ _ _ f hf with hOld|⟨u,rfl,hu,he⟩
  · exact (H.common M.zero (BF.B9 _) f hOld).trans ((HI f hOld).trans
      ((initial_truth_field M HV s _ _ _ f hOld).trans (initial_truth_field M HV s _ _ _ f hf).symm))
  · have hne:u≠M.zero:=fun eq=>he.2 (BF.B7 _ _ he.1 (eq.symm ▸ BF.B9 _))
    rw [initial_truth_field M HV s _ _ _ _ hf]
    simp only [Field.input.injEq,Field.input.injEq,reduceCtorEq,false_or,or_false]
    exact ⟨fun hb=>False.elim (H.extra M.zero (BF.B9 _) u hu he hb),fun e=>False.elim (hne e)⟩

#print axioms large_shape
#print axioms initial_truth_field
#print axioms old_or_extra_field
#print axioms large_init
end ATGPaperIIINativeLargeHostProjection
