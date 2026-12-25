import PaperIVBalancedBlock1084

namespace ATG.PaperIVBalanced1084
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083

theorem block_table_exact (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (r m rp g k a:M.Num) (j:Nat) (hD:suc M rp=blockAreaM M r) (h:BlockEmit M r m s q)
    (hg:M.le g (nv M 2)) (hk:strict M k m) (ha:M.le a rp) (hj:j<3) :
    tableM M rp (blockPosM M m g k) a (q j) ↔
      ∃ v,M.le v r ∧ a=blockWireM M r g v ∧ tableM M r k v (which s g j) := by
  let F:=basic_facts M HV s
  let D:=blockAreaM M r
  have ha' : strict M a D := by change strict M a (blockAreaM M r); rw [←hD]; exact (F.B11 _ _).mp ha
  have hk' := block_row_bound M HV s m g k hg hk
  have hb : strict M (indexM M rp (blockPosM M m g k) a) (M.mul (blockCountM M m) D) := by
    unfold indexM; rw [hD]
    exact strict_le_trans F HV s _ _ _ (rect_inside_general F HV s _ _ a D (le_refl F _) ha')
      (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hk'))
  unfold tableM
  rw [h.1 j hj _ hb]
  constructor
  · rintro ⟨g',hg',k',_,hk',v,hv,he,hv'⟩
    change M.add (M.mul (blockPosM M m g k) (suc M rp)) a =
      M.add (M.mul (blockPosM M m g' k') D) (blockWireM M r g' v) at he
    rw [hD] at he
    obtain ⟨hrow,hwire⟩:=rect_unique_general F HV s _ _ a (blockWireM M r g' v) D ha'
      (block_wire_bound M HV s r g' v hg' hv) he
    obtain ⟨rfl,rfl⟩:=rect_unique_general F HV s g g' k k' m hk hk' hrow
    exact ⟨v,hv,hwire,hv'⟩
  · rintro ⟨v,hv,rfl,hv'⟩
    exact ⟨g,hg,k,hk.1,hk,v,hv,by unfold indexM blockAddressM; rw [hD],hv'⟩

theorem block_table_at (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (r m rp g k v:M.Num) (j:Nat) (hD:suc M rp=blockAreaM M r) (h:BlockEmit M r m s q)
    (hg:M.le g (nv M 2)) (hk:strict M k m) (hv:M.le v r) (hj:j<3) :
    tableM M rp (blockPosM M m g k) (blockWireM M r g v) (q j) ↔
      tableM M r k v (which s g j) := by
  let F:=basic_facts M HV s
  have hwb:=block_wire_bound M HV s r g v hg hv
  rw [←hD] at hwb
  rw [block_table_exact M HV s q r m rp g k _ j hD h hg hk ((F.B11 _ _).mpr hwb) hj]
  constructor
  · rintro ⟨a,ha,he,ht⟩
    obtain ⟨_,rfl⟩:=rect_unique_general F HV s g g v a (suc M r)
      ((F.B11 _ _).mp hv) ((F.B11 _ _).mp ha) he
    exact ht
  · exact fun h=>⟨v,hv,rfl,h⟩

theorem block_tag_exact (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (m g k:M.Num) (h:BlockEmit M M.zero m s q) (hg:M.le g (nv M 2)) (hk:strict M k m) :
    M.bit (blockPosM M m g k) (q 3) ↔ M.bit k (which s g 3) := by
  let F:=basic_facts M HV s
  rw [h.2 _ (block_row_bound M HV s m g k hg hk)]
  constructor
  · rintro ⟨g',hg',k',_,hk',he,ht⟩
    obtain ⟨rfl,rfl⟩:=rect_unique_general F HV s g g' k k' m hk hk' he
    exact ht
  · exact fun ht=>⟨g,hg,k,hk.1,hk,rfl,ht⟩

theorem block_tag_at (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (r m g k:M.Num) (h:BlockEmit M r m s q) (hg:M.le g (nv M 2)) (hk:strict M k m) :
    M.bit (blockPosM M m g k) (q 3) ↔ M.bit k (which s g 3) := by
  let F:=basic_facts M HV s
  rw [h.2 _ (block_row_bound M HV s m g k hg hk)]
  constructor
  · rintro ⟨g',hg',k',_,hk',he,ht⟩
    obtain ⟨rfl,rfl⟩:=rect_unique_general F HV s g g' k k' m hk hk' he
    exact ht
  · exact fun ht=>⟨g,hg,k,hk.1,hk,rfl,ht⟩

theorem block_WF (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (r m rp:M.Num) (hD:suc M rp=blockAreaM M r) (h:BlockEmit M r m s q)
    (hWF:∀ g,M.le g (nv M 2)→GateWF M r m (which s g)) : GateWF M rp (blockCountM M m) q := by
  let F:=basic_facts M HV s
  intro K hK
  obtain ⟨g,hg,k,hk,rfl⟩:=block_row_coverage M HV s m K hK
  obtain ⟨a,b,c,ha,hb,hc,ht,huniq⟩:=hWF g hg k hk
  have hbnd (v:M.Num) (hv:M.le v r) : M.le (blockWireM M r g v) rp := by
    have hh:=block_wire_bound M HV s r g v hg hv
    rw [←hD] at hh; exact (F.B11 _ _).mpr hh
  refine ⟨blockWireM M r g a,blockWireM M r g b,blockWireM M r g c,hbnd a ha,hbnd b hb,hbnd c hc,?_,?_⟩
  · exact ⟨(block_table_at M HV s q r m rp g k a 0 hD h hg hk ha (by decide)).mpr ht.1,
      (block_table_at M HV s q r m rp g k b 1 hD h hg hk hb (by decide)).mpr ht.2.1,
      (block_table_at M HV s q r m rp g k c 2 hD h hg hk hc (by decide)).mpr ht.2.2⟩
  · intro a' b' c' ha' hb' hc' ht'
    obtain ⟨A,hA,hea,hA'⟩:=(block_table_exact M HV s q r m rp g k a' 0 hD h hg hk ha' (by decide)).mp ht'.1
    obtain ⟨B,hB,heb,hB'⟩:=(block_table_exact M HV s q r m rp g k b' 1 hD h hg hk hb' (by decide)).mp ht'.2.1
    obtain ⟨C,hC,hec,hC'⟩:=(block_table_exact M HV s q r m rp g k c' 2 hD h hg hk hc' (by decide)).mp ht'.2.2
    obtain ⟨heA,heB,heC⟩:=huniq A B C hA hB hC ⟨hA',hB',hC'⟩
    exact ⟨by rwa [heA] at hea,by rwa [heB] at heb,by rwa [heC] at hec⟩

theorem uniform_three_block_compiler (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M)
    (r m:M.Num) (hWF:∀ g,M.le g (nv M 2)→GateWF M r m (which s g)) :
    ∃ rp q,suc M rp=blockAreaM M r ∧ BlockEmit M r m s q ∧ GateWF M rp (blockCountM M m) q := by
  obtain ⟨rp,hD⟩:=block_wire_predecessor M HV s r
  obtain ⟨q,h⟩:=block_tables_exist M HV r m s
  exact ⟨rp,q,hD,h,block_WF M HV s q r m rp hD h hWF⟩

end ATG.PaperIVBalanced1084
