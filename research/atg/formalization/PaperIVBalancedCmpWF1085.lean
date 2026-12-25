import PaperIVBalancedCmpExact1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084

def CostWF (M:Model) (r w:M.Num) (s:SEnv M) : Prop :=
  ∀ i,strict M i w→∃ v,M.le v r ∧ tableM M r i v (s 4) ∧
    ∀ v',M.le v' r→tableM M r i v' (s 4)→v'=v

theorem cost_at (M:Model) (r w i g a v:M.Num) (s:SEnv M)
    (h:CostWF M r w s) (hi:strict M i w) (hv:M.le v r) (hsel:tableM M r i v (s 4)) :
    CostBit M r i g a s ↔ a=blockWireM M r g v := by
  obtain ⟨v',hv',hsel',hun⟩:=h i hi
  have he:=hun v hv hsel
  constructor
  · rintro ⟨u,hu,hselu,hua⟩
    rw [hun u hu hselu,←he] at hua
    exact hua
  · exact fun ha=>⟨v,hv,hsel,ha⟩

theorem cmp_slot_exhaust (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (l:M.Num)
    (hl:M.le l (nv M 3)) : l=M.zero ∨ l=M.one ∨ l=nv M 2 ∨ l=nv M 3 := by
  let F:=basic_facts M HV s
  obtain ⟨i,hi,he⟩:=numeral_exhaust F l 3 hl
  have h:i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact Or.inl he
  · exact Or.inr (Or.inl (he.trans (zero_add F HV s _)))
  · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr he))

noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
def CmpWires (M:Model) (rp r i l v:M.Num) : M.Num × M.Num × M.Num :=
  if l=M.zero then (blockWireM M r (nv M 2) v,blockWireM M r M.one v,auxM M rp i M.one)
  else if l=M.one then (blockWireM M r M.one v,auxM M rp i M.zero,auxM M rp i (nv M 2))
  else if l=nv M 2 then (auxM M rp i M.one,auxM M rp i (nv M 2),auxM M rp i (nv M 3))
  else (auxM M rp i M.zero,auxM M rp i (nv M 3),auxM M rp (suc M i) M.zero)
-- CmpWires above is a semantic tuple, independent of any external allocator.

theorem cmp_recipe_exact (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M)
    (rp r w i l v a:M.Num) (j:Nat) (h:CostWF M r w s) (hi:strict M i w)
    (hl:M.le l (nv M 3)) (hv:M.le v r) (hsel:tableM M r i v (s 4)) :
    CmpRecipe M rp r i l a j s ↔
      a=if j=0 then (CmpWires M rp r i l v).1
        else if j=1 then (CmpWires M rp r i l v).2.1 else (CmpWires M rp r i l v).2.2 := by
  let F:=basic_facts M HV s
  have h01:=slot_zero_ne_one M HV s
  have h20:=slot_two_ne_zero M HV s
  have h21:=slot_two_ne_one M HV s
  have h30:nv M 3≠M.zero:=nv_ne F 3 0 (by decide)
  have h31:nv M 3≠M.one := by
    have h1:nv M 1=M.one:=zero_add F HV s _
    rw [←h1]; exact nv_ne F 3 1 (by decide)
  have h32:=nv_ne F 3 2 (by decide)
  have hC:=cost_at M r w i M.one a v s h hi hv hsel
  have hN:=cost_at M r w i (nv M 2) a v s h hi hv hsel
  rcases cmp_slot_exhaust M HV s l hl with rfl|rfl|rfl|rfl <;>
    by_cases hj:j=0 <;> by_cases hj1:j=1 <;>
    simp [CmpRecipe,CmpWires,hj,hj1,h01,Ne.symm h01,h20,h21,Ne.symm h20,Ne.symm h21,
      h30,h31,h32,Ne.symm h30,Ne.symm h31,Ne.symm h32,hC,hN]

theorem cmp_wires_bound (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M)
    (rp r w i l v:M.Num) (hD:suc M rp=blockAreaM M r)
    (hi:strict M i w) (hl:M.le l (nv M 3)) (hv:M.le v r) :
    M.le (CmpWires M rp r i l v).1 (cmpMaxM M rp w) ∧
    M.le (CmpWires M rp r i l v).2.1 (cmpMaxM M rp w) ∧
    M.le (CmpWires M rp r i l v).2.2 (cmpMaxM M rp w) := by
  let F:=basic_facts M HV s
  have bw (g:M.Num) (hg:M.le g (nv M 2)) : M.le (blockWireM M r g v) (cmpMaxM M rp w) := by
    have hb:=block_wire_bound M HV s r g v hg hv
    rw [←hD] at hb
    exact cmp_old_coord M HV s rp w _ ((F.B11 _ _).mpr hb)
  have h0:=cmp_state_bound M HV s rp w i hi.1
  have h1:=cmp_aux_bound M HV s rp w i M.one hi (le_trans F HV s _ _ _ (slot_one_le_two M HV s) (nv_le F 2 3 (by decide)))
  have h2:=cmp_aux_bound M HV s rp w i (nv M 2) hi (nv_le F 2 3 (by decide))
  have h3:=cmp_aux_bound M HV s rp w i (nv M 3) hi (le_refl F _)
  have h4:=cmp_state_bound M HV s rp w (suc M i) (suc_le_of_strict F _ _ hi)
  have h01:=slot_zero_ne_one M HV s
  have h20:=slot_two_ne_zero M HV s
  have h21:=slot_two_ne_one M HV s
  have h30:nv M 3≠M.zero:=nv_ne F 3 0 (by decide)
  have h31:nv M 3≠M.one := by
    have h1:nv M 1=M.one:=zero_add F HV s _
    rw [←h1]; exact nv_ne F 3 1 (by decide)
  have h32:=nv_ne F 3 2 (by decide)
  rcases cmp_slot_exhaust M HV s l hl with rfl|rfl|rfl|rfl
  · simpa [CmpWires] using And.intro (bw (nv M 2) (le_refl F _)) (And.intro (bw M.one (slot_one_le_two M HV s)) h1)
  · simpa [CmpWires,Ne.symm h01] using And.intro (bw M.one (slot_one_le_two M HV s)) (And.intro h0 h2)
  · simpa [CmpWires,h20,h21] using And.intro h1 (And.intro h2 h3)
  · simpa [CmpWires,h30,h31,h32] using And.intro h0 (And.intro h3 h4)

theorem cmp_tail_triple (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w i l v a b c:M.Num) (h:CmpEmit M rp r m w s q)
    (hC:CostWF M r w s) (hi:strict M i w) (hl:M.le l (nv M 3)) (hv:M.le v r)
    (hsel:tableM M r i v (s 4))
    (ha:M.le a (cmpMaxM M rp w)) (hb:M.le b (cmpMaxM M rp w)) (hc:M.le c (cmpMaxM M rp w)) :
    Triple M (cmpMaxM M rp w) (cmpRowM M m i l) a b c q ↔
      a=(CmpWires M rp r i l v).1 ∧ b=(CmpWires M rp r i l v).2.1 ∧ c=(CmpWires M rp r i l v).2.2 := by
  unfold Triple
  rw [cmp_tail_table M HV s q rp r m w i l a 0 h hi hl ha (by decide),
    cmp_tail_table M HV s q rp r m w i l b 1 h hi hl hb (by decide),
    cmp_tail_table M HV s q rp r m w i l c 2 h hi hl hc (by decide),
    cmp_recipe_exact M HV s rp r w i l v a 0 hC hi hl hv hsel,
    cmp_recipe_exact M HV s rp r w i l v b 1 hC hi hl hv hsel,
    cmp_recipe_exact M HV s rp r w i l v c 2 hC hi hl hv hsel]
  simp

theorem cmp_descriptor_WF (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w:M.Num) (hD:suc M rp=blockAreaM M r)
    (h:CmpEmit M rp r m w s q) (hWF:GateWF M rp m s) (hC:CostWF M r w s) :
    GateWF M (cmpMaxM M rp w) (cmpCountM M m w) q := by
  let F:=basic_facts M HV s
  intro k hk
  rcases cmp_row_coverage M HV s m w k hk with ho|heinit|hefinal|⟨i,hi,l,hl,hetail⟩
  · obtain ⟨a,b,c,ha,hb,hc,ht,hun⟩:=hWF k ho
    have ha':=cmp_old_coord M HV s rp w a ha
    have hb':=cmp_old_coord M HV s rp w b hb
    have hc':=cmp_old_coord M HV s rp w c hc
    refine ⟨a,b,c,ha',hb',hc',⟨(cmp_old_table M HV s q rp r m w k a 0 h ho ha' (by decide)).mpr ⟨ha,ht.1⟩,
      (cmp_old_table M HV s q rp r m w k b 1 h ho hb' (by decide)).mpr ⟨hb,ht.2.1⟩,
      (cmp_old_table M HV s q rp r m w k c 2 h ho hc' (by decide)).mpr ⟨hc,ht.2.2⟩⟩,?_⟩
    intro A B C hA hB hC hT
    obtain ⟨hA',hA''⟩:=(cmp_old_table M HV s q rp r m w k A 0 h ho hA (by decide)).mp hT.1
    obtain ⟨hB',hB''⟩:=(cmp_old_table M HV s q rp r m w k B 1 h ho hB (by decide)).mp hT.2.1
    obtain ⟨hC',hC''⟩:=(cmp_old_table M HV s q rp r m w k C 2 h ho hC (by decide)).mp hT.2.2
    exact hun A B C hA' hB' hC' ⟨hA'',hB'',hC''⟩
  · rw [heinit]
    let a:=auxM M rp M.zero M.zero
    have ha:=cmp_state_bound M HV s rp w M.zero (F.B9 _)
    exact ⟨a,a,a,ha,ha,ha,⟨(cmp_init_table M HV s q rp r m w a 0 h ha (by decide)).mpr rfl,
      (cmp_init_table M HV s q rp r m w a 1 h ha (by decide)).mpr rfl,
      (cmp_init_table M HV s q rp r m w a 2 h ha (by decide)).mpr rfl⟩,
      fun A B C hA hB hC hT=>⟨(cmp_init_table M HV s q rp r m w A 0 h hA (by decide)).mp hT.1,
        (cmp_init_table M HV s q rp r m w B 1 h hB (by decide)).mp hT.2.1,
        (cmp_init_table M HV s q rp r m w C 2 h hC (by decide)).mp hT.2.2⟩⟩
  · rw [hefinal]
    let a:=auxM M rp w M.zero
    have ha:=cmp_state_bound M HV s rp w w (le_refl F _)
    exact ⟨a,a,a,ha,ha,ha,⟨(cmp_final_table M HV s q rp r m w a 0 h ha (by decide)).mpr rfl,
      (cmp_final_table M HV s q rp r m w a 1 h ha (by decide)).mpr rfl,
      (cmp_final_table M HV s q rp r m w a 2 h ha (by decide)).mpr rfl⟩,
      fun A B C hA hB hC hT=>⟨(cmp_final_table M HV s q rp r m w A 0 h hA (by decide)).mp hT.1,
        (cmp_final_table M HV s q rp r m w B 1 h hB (by decide)).mp hT.2.1,
        (cmp_final_table M HV s q rp r m w C 2 h hC (by decide)).mp hT.2.2⟩⟩
  · rw [hetail]
    obtain ⟨v,hv,hsel,hun⟩:=hC i hi
    let a:=(CmpWires M rp r i l v).1
    let b:=(CmpWires M rp r i l v).2.1
    let c:=(CmpWires M rp r i l v).2.2
    obtain ⟨ha,hb,hc⟩:=cmp_wires_bound M HV s rp r w i l v hD hi hl hv
    exact ⟨a,b,c,ha,hb,hc,(cmp_tail_triple M HV s q rp r m w i l v a b c h hC hi hl hv hsel ha hb hc).mpr ⟨rfl,rfl,rfl⟩,
      fun A B C hA hB hCc hT=>(cmp_tail_triple M HV s q rp r m w i l v A B C h hC hi hl hv hsel hA hB hCc).mp hT⟩
end
end ATG.PaperIVBalanced1085
