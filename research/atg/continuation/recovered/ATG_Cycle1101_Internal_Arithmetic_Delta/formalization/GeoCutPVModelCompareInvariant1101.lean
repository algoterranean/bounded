import GeoCutPVModelCompareStep1101

/-! The actual lexicographic comparator invariant is preserved by its
formed step in every indicated arithmetic model, with no standard values. -/
namespace ATG.GeoCutPVModelCompareInvariant1101
open ATG.BinaryPVFOL
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelLength1101 ATG.GeoCutPVModelCompareStep1101
noncomputable section
set_option maxHeartbeats 3000000

def ltM (M:Structure)(a b:M.Carrier):Prop:=M.le a b∧a≠b

theorem lt_not_reverse (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){a b:M.Carrier}(ha:ltM M a b):¬M.le b a:=by
  intro hba;exact ha.2 (le_antisymmM M h hi hb a b ha.1 hba)

theorem double_lt_children (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    {p q u v:M.Carrier}(hpq:ltM M p q)
    (hu:u=doubleM M p∨u=succM M (doubleM M p))
    (hv:v=doubleM M q∨v=succM M (doubleM M q)):ltM M u v:=by
  have hx:M.le u (succM M (doubleM M p)):=by
    rcases hu with rfl|rfl
    · exact right_mono M h hi _ _ (le_reflM M h hi _)
    · exact le_reflM M h hi _
  have hy:M.le (doubleM M q) v:=by
    rcases hv with rfl|rfl
    · exact le_reflM M h hi _
    · exact right_mono M h hi _ _ (le_reflM M h hi _)
  have hg:ltM M (succM M (doubleM M p)) (doubleM M q):=
    (succ_leM M h _ _).mp (double_strict M h hi hb hpq.1 hpq.2)
  refine ⟨le_transM M h hi hb _ _ hy _ (le_transM M h hi hb _ _ hg.1 _ hx),?_⟩
  intro he
  have hrev:M.le (doubleM M q) (succM M (doubleM M p)):=le_transM M h hi hb _ _ hx _ (he.symm ▸ hy)
  exact lt_not_reverse M h hi hb hg hrev

theorem lt_succ_self (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(a:M.Carrier):ltM M a (succM M a):=by
  refine ⟨right_mono M h hi _ _ (le_reflM M h hi _),?_⟩
  intro he;apply not_succ_le_self M h a;rw [←he];exact le_reflM M h hi _

def compInvariant (M:Structure)(a b j s:M.Carrier):Prop:=M.le a b↔
    ltM M (mspM M a j) (mspM M b j)∨(mspM M a j=mspM M b j∧s=oneM M)

theorem comparison_step_invariant (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M)
    (a b j s:M.Carrier)(hs:compInvariant M a b j s):
    compInvariant M a b (succM M j) (compStepM M s j a b):=by
  let p:=mspM M a (succM M j)
  let q:=mspM M b (succM M j)
  let u:=mspM M a j
  let v:=mspM M b j
  have hU: (bitM M a j=zeroM M∧u=doubleM M p)∨(bitM M a j=oneM M∧u=succM M (doubleM M p)):=bit_decompositionM M h hi hb a j
  have hV: (bitM M b j=zeroM M∧v=doubleM M q)∨(bitM M b j=oneM M∧v=succM M (doubleM M q)):=bit_decompositionM M h hi hb b j
  have hu:u=doubleM M p∨u=succM M (doubleM M p):=hU.imp And.right And.right
  have hv:v=doubleM M q∨v=succM M (doubleM M q):=hV.imp And.right And.right
  change (M.le a b↔ltM M u v∨(u=v∧s=oneM M)) at hs
  change M.le a b↔ltM M p q∨(p=q∧compStepM M s j a b=oneM M)
  rw [hs]
  by_cases hpq:p=q
  · have hn:¬ltM M p q:=fun he=>he.2 hpq
    simp only [hn,false_or,hpq,true_and,step_one_iff M h hi]
    rcases hU with ⟨hA0,hu0⟩|⟨hA1,hu1⟩ <;> rcases hV with ⟨hB0,hv0⟩|⟨hB1,hv1⟩
    · rw [hu0,hv0,hpq];simp [ltM,hA0,hB0,one_ne_zero M h,Ne.symm (one_ne_zero M h)]
    · rw [hu0,hv1,hpq];simp [lt_succ_self M h hi,hA0,hB1,one_ne_zero M h,Ne.symm (one_ne_zero M h)]
    · have he:succM M (doubleM M q)≠doubleM M q:=(lt_succ_self M h hi _).2.symm
      have hn:¬ltM M (succM M (doubleM M q)) (doubleM M q):=fun e=>not_succ_le_self M h _ e.1
      rw [hu1,hv0,hpq];simp [hn,he,hA1,hB0,one_ne_zero M h,Ne.symm (one_ne_zero M h),ltM,not_succ_le_self M h]
    · rw [hu1,hv1,hpq];simp [ltM,hA1,hB1,one_ne_zero M h]
  · rcases le_totalM M h hi q p with hl|hr
    · have hp:ltM M p q:=⟨hl,hpq⟩
      have huv:=double_lt_children M h hi hb hp hu hv
      simp [hp,huv]
    · have hq:ltM M q p:=⟨hr,Ne.symm hpq⟩
      have hvu:=double_lt_children M h hi hb hq hv hu
      have hn:¬ltM M p q:=fun h1=>lt_not_reverse M h hi hb hq h1.1
      have hn2:¬ltM M u v:=fun h1=>lt_not_reverse M h hi hb hvu h1.1
      simp [hn,hpq,hn2,Ne.symm hvu.2]

#print axioms comparison_step_invariant
end
end ATG.GeoCutPVModelCompareInvariant1101
