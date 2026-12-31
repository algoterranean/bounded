import TrimSyntax3478
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace G3478
open G3470 ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.PrefixInternal PaperI.PrefixAcquire
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith

def Block (M:Model)(B:M.Num)(T Y:M.Str):Prop :=
  M.le (M.length Y) B ∧ ∀j,M.bit j Y↔strict M j B∧M.bit j T

theorem total_block_projection (M:Model)(H:Satisfies M V0.Axiom)(B:M.Num)(T:M.Str) :
    ∃Y:M.Str,Block M B T Y := by
  let s:SEnv M:=fun _=>T
  let F:=basic_facts M H s
  obtain ⟨Y,hY,h⟩:=project_block M H T B M.zero
  refine ⟨Y,hY,?_⟩
  intro j
  have hs:∀i,strict M i B→(M.bit i Y↔M.bit i T):=by
    intro i hi
    simpa [zero_add F H s i] using h i hi
  constructor
  · intro hbit
    have hlt:=strict_le_trans F H s _ _ _ (F.L1 _ _ hbit) hY
    exact ⟨hlt,(hs j hlt).mp hbit⟩
  · rintro ⟨hlt,hbit⟩
    exact (hs j hlt).mpr hbit

theorem total_marked_padding (M:Model)(H:Satisfies M V0.Axiom)(B:M.Num)(Y:M.Str)
    (hY:M.le (M.length Y) B):
    ∃T:M.Str,M.length T=suc M B∧Block M B T Y := by
  let s:SEnv M:=fun _=>Y
  let F:=basic_facts M H s
  have hz:strict M M.zero (suc M B):=(F.B11 _ _).mp (F.B9 _)
  obtain ⟨T,hT,ht⟩:=trace_projection_v0 M H Y (suc M B) hz B rfl
  refine ⟨T,hT,hY,?_⟩
  intro j
  constructor
  · intro hb
    have hj:=strict_le_trans F H s _ _ _ (F.L1 _ _ hb) hY
    exact ⟨hj,(ht j ((F.B11 _ _).mp hj.1)).mpr (Or.inr hb)⟩
  · rintro ⟨hj,hb⟩
    rcases (ht j ((F.B11 _ _).mp hj.1)).mp hb with he|hh
    · exact False.elim (hj.2 he)
    · exact hh

-- Canonical length is witnessed by the end of the true-bit support,
-- rather than inferred from the physical padded size of the container.
def LengthRule (M:Model)(B l:M.Num)(T:M.Str):Prop :=
  (l=M.zero∨∃k,M.le k l∧suc M k=l∧M.bit k T)∧
  ∀j,strict M j B→M.le l j→¬M.bit j T

theorem length_rule_exact (M:Model)(H:Satisfies M V0.Axiom)(B l:M.Num)(T Y:M.Str)
    (hY:Block M B T Y)(hl:M.le l B):
    LengthRule M B l T ↔ M.length Y=l := by
  let s:SEnv M:=fun _=>T
  let F:=basic_facts M H s
  constructor
  · rintro ⟨he,hall⟩
    have hle:M.le l (M.length Y) := by
      rcases he with h0|⟨k,_,hk,hbit⟩
      · rw [h0];exact F.B9 _
      · have hkb:strict M k B := strict_le_trans F H s _ _ _ ((F.B11 _ _).mp (le_refl F k)) (hk.symm ▸ hl)
        have hb: M.bit k Y := (hY.2 k).mpr ⟨hkb,hbit⟩
        rw [←hk];exact suc_le_of_strict F _ _ (F.L1 _ _ hb)
    have hge:M.le (M.length Y) l := by
      by_contra hng
      have hlt:strict M l (M.length Y):=⟨hle,fun h=>hng (h ▸ le_refl F l)⟩
      have hn:M.length Y≠M.zero := by
        intro h;rw [h] at hlt
        exact hlt.2 (F.B7 _ _ hlt.1 (F.B9 _))
      obtain ⟨j,_,hj⟩:=F.B12 _ hn
      have hjY:=F.L2 j Y hj
      have hjB:=strict_le_trans F H s _ _ _ (F.L1 _ _ hjY) hY.1
      have hlj:M.le l j := by apply (F.B11 _ _).mpr;rw [hj]; exact hlt
      exact hall j hjB hlj ((hY.2 j).mp hjY).2
    exact F.B7 _ _ hge hle
  · intro he
    constructor
    · by_cases hz:l=M.zero
      · exact Or.inl hz
      · obtain ⟨j,hj,hj'⟩:=F.B12 _ hz
        have hb:=F.L2 j Y (hj'.trans he.symm)
        exact Or.inr ⟨j,hj,hj',((hY.2 j).mp hb).2⟩
    · intro j hj hlj hb
      have hh:=F.L1 j Y ((hY.2 j).mpr ⟨hj,hb⟩)
      rw [he] at hh
      exact hh.2 (F.B7 _ _ hh.1 hlj)

#print axioms total_block_projection
#print axioms total_marked_padding
#print axioms length_rule_exact
end G3478
