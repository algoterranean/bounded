import PaperIVBalancedCmpWF1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P

def CmpLocal (M:Model) (rp r i v:M.Num) (W:M.Str) : Prop :=
  let a:=M.bit (blockWireM M r (nv M 2) v) W
  let b:=M.bit (blockWireM M r M.one v) W
  let old:=M.bit (auxM M rp i M.zero) W
  let d:=M.bit (auxM M rp i M.one) W
  let e:=M.bit (auxM M rp i (nv M 2)) W
  let f:=M.bit (auxM M rp i (nv M 3)) W
  let next:=M.bit (auxM M rp (suc M i) M.zero) W
  (d↔Xor a b) ∧ (e↔Xor b old) ∧ (f↔d ∧ e) ∧ (next↔Xor old f)

def CmpTrace (M:Model) (rp r w:M.Num) (s:SEnv M) (W:M.Str) : Prop :=
  ¬M.bit (auxM M rp M.zero M.zero) W ∧ ¬M.bit (auxM M rp w M.zero) W ∧
    ∀ i,strict M i w→∀ v,M.le v r→tableM M r i v (s 4)→CmpLocal M rp r i v W

def CmpOldChecks (M:Model) (rp m:M.Num) (s:SEnv M) (W:M.Str) : Prop :=
  ∀ k,strict M k m→∀ a b c,M.le a rp→M.le b rp→M.le c rp→Triple M rp k a b c s→GateSem M k a b c s W

theorem cmp_old_gate_sem (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w k a b c:M.Num) (h:CmpEmit M rp r m w s q) (hk:strict M k m) (W:M.Str) :
    GateSem M k a b c q W ↔ GateSem M k a b c s W := by
  unfold GateSem
  have ht:=cmp_old_tag M HV s q rp r m w k h hk
  by_cases hb:M.bit k (s 3)
  · simp [hb,ht.mpr hb]
  · have hb':¬M.bit k (q 3):=fun h=>hb (ht.mp h)
    simp [hb,hb']

theorem cmp_tail_gate_sem (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w i l v:M.Num) (h:CmpEmit M rp r m w s q)
    (hi:strict M i w) (hl:M.le l (nv M 3)) (W:M.Str) :
    let T:=CmpWires M rp r i l v
    GateSem M (cmpRowM M m i l) T.1 T.2.1 T.2.2 q W ↔
      if l=nv M 2 then (M.bit T.2.2 W ↔ M.bit T.1 W ∧ M.bit T.2.1 W)
      else (M.bit T.2.2 W ↔ Xor (M.bit T.1 W) (M.bit T.2.1 W)) := by
  dsimp only
  unfold GateSem
  have ht:=cmp_tail_tag M HV s q rp r m w i l h hi hl
  by_cases hb:l=nv M 2
  · have ht':M.bit (cmpRowM M m i l) (q 3):=ht.mpr hb
    rw [if_pos ht',if_pos hb]
  · have hb':¬M.bit (cmpRowM M m i l) (q 3):=fun h=>hb (ht.mp h)
    simp [hb,hb']

theorem cmp_four_gate_iff (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w i v:M.Num) (h:CmpEmit M rp r m w s q)
    (hi:strict M i w) (W:M.Str) :
    (∀ l,M.le l (nv M 3)→
      GateSem M (cmpRowM M m i l) (CmpWires M rp r i l v).1
        (CmpWires M rp r i l v).2.1 (CmpWires M rp r i l v).2.2 q W) ↔
      CmpLocal M rp r i v W := by
  let F:=basic_facts M HV s
  have h01:=slot_zero_ne_one M HV s
  have h20:=slot_two_ne_zero M HV s
  have h21:=slot_two_ne_one M HV s
  have h30:nv M 3≠M.zero:=nv_ne F 3 0 (by decide)
  have h31:nv M 3≠M.one := by
    have h1:nv M 1=M.one:=zero_add F HV s _
    rw [←h1]; exact nv_ne F 3 1 (by decide)
  have h32:=nv_ne F 3 2 (by decide)
  have h1:=le_trans F HV s _ _ _ (slot_one_le_two M HV s) (nv_le F 2 3 (by decide))
  have h0:=cmp_tail_gate_sem M HV s q rp r m w i M.zero v h hi (F.B9 _) W
  have h1' :=cmp_tail_gate_sem M HV s q rp r m w i M.one v h hi h1 W
  have h2:=cmp_tail_gate_sem M HV s q rp r m w i (nv M 2) v h hi (nv_le F 2 3 (by decide)) W
  have h3:=cmp_tail_gate_sem M HV s q rp r m w i (nv M 3) v h hi (le_refl F _) W
  simp [CmpWires,Ne.symm h20] at h0
  simp [CmpWires,Ne.symm h01,Ne.symm h21] at h1'
  simp [CmpWires,h20,h21] at h2
  simp [CmpWires,h30,h31,h32] at h3
  constructor
  · intro hL
    exact ⟨h0.mp (by simpa [CmpWires] using hL M.zero (F.B9 _)),
      h1'.mp (by simpa [CmpWires,Ne.symm h01] using hL M.one h1),
      h2.mp (by simpa [CmpWires,h20,h21] using hL (nv M 2) (nv_le F 2 3 (by decide))),
      h3.mp (by simpa [CmpWires,h30,h31,h32] using hL (nv M 3) (le_refl F _))⟩
  · rintro ⟨hA,hB,hC,hD⟩ l hl
    rcases cmp_slot_exhaust M HV s l hl with rfl|rfl|rfl|rfl
    · simpa [CmpWires] using h0.mpr hA
    · simpa [CmpWires,Ne.symm h01] using h1'.mpr hB
    · simpa [CmpWires,h20,h21] using h2.mpr hC
    · simpa [CmpWires,h30,h31,h32] using h3.mpr hD

theorem cmp_init_zero (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w:M.Num) (h:CmpEmit M rp r m w s q) (W:M.Str) :
    GateSem M m (auxM M rp M.zero M.zero) (auxM M rp M.zero M.zero) (auxM M rp M.zero M.zero) q W ↔
      ¬M.bit (auxM M rp M.zero M.zero) W := by
  simp [GateSem,cmp_init_tag M HV s q rp r m w h,Xor]

theorem cmp_final_zero (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w:M.Num) (h:CmpEmit M rp r m w s q) (W:M.Str) :
    GateSem M (cmpFinalM M m w) (auxM M rp w M.zero) (auxM M rp w M.zero) (auxM M rp w M.zero) q W ↔
      ¬M.bit (auxM M rp w M.zero) W := by
  simp [GateSem,cmp_final_tag M HV s q rp r m w h,Xor]

theorem cmp_witness_iff (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w:M.Num) (hD:suc M rp=blockAreaM M r)
    (h:CmpEmit M rp r m w s q) (hC:CostWF M r w s) (W:M.Str) :
    GateWitness M (cmpMaxM M rp w) (cmpCountM M m w) q W ↔
      VLayout M (cmpMaxM M rp w) W ∧ CmpOldChecks M rp m s W ∧ CmpTrace M rp r w s W := by
  let F:=basic_facts M HV s
  constructor
  · rintro ⟨hl,hv⟩
    refine ⟨hl,?_,?_,?_,?_⟩
    · intro k hk a b c ha hb hc ht
      have ha':=cmp_old_coord M HV s rp w a ha
      have hb':=cmp_old_coord M HV s rp w b hb
      have hc':=cmp_old_coord M HV s rp w c hc
      exact (cmp_old_gate_sem M HV s q rp r m w k a b c h hk W).mp
        (hv k (cmp_older_bound M HV s m w k hk) a b c ha' hb' hc'
          ⟨(cmp_old_table M HV s q rp r m w k a 0 h hk ha' (by decide)).mpr ⟨ha,ht.1⟩,
           (cmp_old_table M HV s q rp r m w k b 1 h hk hb' (by decide)).mpr ⟨hb,ht.2.1⟩,
           (cmp_old_table M HV s q rp r m w k c 2 h hk hc' (by decide)).mpr ⟨hc,ht.2.2⟩⟩)
    · let a:=auxM M rp M.zero M.zero
      have ha:=cmp_state_bound M HV s rp w M.zero (F.B9 _)
      exact (cmp_init_zero M HV s q rp r m w h W).mp (hv m (cmp_init_bound M HV s m w) a a a ha ha ha
        ⟨(cmp_init_table M HV s q rp r m w a 0 h ha (by decide)).mpr rfl,
         (cmp_init_table M HV s q rp r m w a 1 h ha (by decide)).mpr rfl,
         (cmp_init_table M HV s q rp r m w a 2 h ha (by decide)).mpr rfl⟩)
    · let a:=auxM M rp w M.zero
      have ha:=cmp_state_bound M HV s rp w w (le_refl F _)
      exact (cmp_final_zero M HV s q rp r m w h W).mp (hv _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩ a a a ha ha ha
        ⟨(cmp_final_table M HV s q rp r m w a 0 h ha (by decide)).mpr rfl,
         (cmp_final_table M HV s q rp r m w a 1 h ha (by decide)).mpr rfl,
         (cmp_final_table M HV s q rp r m w a 2 h ha (by decide)).mpr rfl⟩)
    · intro i hi v hv' hs
      apply (cmp_four_gate_iff M HV s q rp r m w i v h hi W).mp
      intro l hl
      obtain ⟨ha,hb,hc⟩:=cmp_wires_bound M HV s rp r w i l v hD hi hl hv'
      exact hv _ (cmp_row_bound M HV s m w i l hi hl) _ _ _ ha hb hc
        ((cmp_tail_triple M HV s q rp r m w i l v _ _ _ h hC hi hl hv' hs ha hb hc).mpr ⟨rfl,rfl,rfl⟩)
  · rintro ⟨hl,hOld,hInit,hFinal,hStep⟩
    refine ⟨hl,?_⟩
    intro k hk a b c ha hb hc ht
    rcases cmp_row_coverage M HV s m w k hk with ho|heinit|hefinal|⟨i,hi,l,hl',hetail⟩
    · obtain ⟨ha',ha''⟩:=(cmp_old_table M HV s q rp r m w k a 0 h ho ha (by decide)).mp ht.1
      obtain ⟨hb',hb''⟩:=(cmp_old_table M HV s q rp r m w k b 1 h ho hb (by decide)).mp ht.2.1
      obtain ⟨hc',hc''⟩:=(cmp_old_table M HV s q rp r m w k c 2 h ho hc (by decide)).mp ht.2.2
      exact (cmp_old_gate_sem M HV s q rp r m w k a b c h ho W).mpr (hOld k ho a b c ha' hb' hc' ⟨ha'',hb'',hc''⟩)
    · subst k
      obtain ⟨ha',hb',hc'⟩:And (a=auxM M rp M.zero M.zero) (And (b=auxM M rp M.zero M.zero) (c=auxM M rp M.zero M.zero)) :=
        ⟨(cmp_init_table M HV s q rp r m w a 0 h ha (by decide)).mp ht.1,
         (cmp_init_table M HV s q rp r m w b 1 h hb (by decide)).mp ht.2.1,
         (cmp_init_table M HV s q rp r m w c 2 h hc (by decide)).mp ht.2.2⟩
      rw [ha',hb',hc']; exact (cmp_init_zero M HV s q rp r m w h W).mpr hInit
    · subst k
      obtain ⟨ha',hb',hc'⟩:And (a=auxM M rp w M.zero) (And (b=auxM M rp w M.zero) (c=auxM M rp w M.zero)) :=
        ⟨(cmp_final_table M HV s q rp r m w a 0 h ha (by decide)).mp ht.1,
         (cmp_final_table M HV s q rp r m w b 1 h hb (by decide)).mp ht.2.1,
         (cmp_final_table M HV s q rp r m w c 2 h hc (by decide)).mp ht.2.2⟩
      rw [ha',hb',hc']; exact (cmp_final_zero M HV s q rp r m w h W).mpr hFinal
    · subst k
      obtain ⟨v,hv,hsel,_⟩:=hC i hi
      obtain ⟨ha',hb',hc'⟩:=(cmp_tail_triple M HV s q rp r m w i l v a b c h hC hi hl' hv hsel ha hb hc).mp ht
      rw [ha',hb',hc']
      exact ((cmp_four_gate_iff M HV s q rp r m w i v h hi W).mpr (hStep i hi v hv hsel)) l hl'
end
end ATG.PaperIVBalanced1085
