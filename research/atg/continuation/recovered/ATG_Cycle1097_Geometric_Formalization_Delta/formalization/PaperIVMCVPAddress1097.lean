import PaperIVMCVPAssembly1096
import PaperIVBalancedCoverage1082
namespace ATG.PaperIVMCVPAddress1097
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVMCVPChartRead1096 ATG.PaperIVMCVPAssembly1096 ATG.PaperIVBalanced1082
set_option maxHeartbeats 2000000
def rowCount (M:Model)(g d:M.Num):M.Num := M.add (M.add M.one g) (M.mul (M.mul d g) (spanM M g))
variable {M:Model} (HV:Satisfies M V0.Axiom) (s:SEnv M)
include HV s
theorem positive_one : M.one ≠ M.zero := by
  let F:=basic_facts M HV s
  have h := F.B1 M.zero
  unfold suc at h
  rwa [zero_add F HV s] at h
theorem span_positive (g:M.Num):spanM M g ≠ M.zero := by
  let F:=basic_facts M HV s
  intro h
  have hn:=F.B8 M.one (M.mul (nv M 3) g)
  change M.le M.one (spanM M g) at hn
  rw [h] at hn
  exact positive_one HV s (F.B7 _ _ hn (F.B9 _))
theorem rect_bound (m d i j:M.Num)(hi:strict M i m)(hj:strict M j d):
    strict M (M.add (M.mul i d) j) (M.mul m d) := by
  let F:=basic_facts M HV s
  exact strict_le_trans F HV s _ _ _
    (rect_inside_general F HV s i i j d (le_refl F _) hj)
    (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hi))
theorem span_suc (g:M.Num):spanM M g=suc M (M.mul g (nv M 3)) := by
  let F:=basic_facts M HV s
  unfold spanM suc
  rw [mul_comm F HV s (nv M 3) g,add_comm F HV s M.one]
theorem acc_expand (g z x t j:M.Num):
    M.add (accAddr M g z x t) j=M.add (blockM M g z x) (suc M (M.add (M.mul t (nv M 3)) j)) := by
  let F:=basic_facts M HV s
  unfold accAddr suc
  rw [add_assoc F HV s,add_assoc F HV s,mul_comm F HV s (nv M 3) t,add_comm F HV s M.one]
theorem local_offset_range (g t j:M.Num)(ht:strict M t g)(hj:strict M j (nv M 3)):
    strict M (suc M (M.add (M.mul t (nv M 3)) j)) (spanM M g) := by
  let F:=basic_facts M HV s
  rw [span_suc HV s]
  have hb:=rect_bound HV s g (nv M 3) t j ht hj
  exact ⟨suc_le_suc F _ _ hb.1,fun he=>hb.2 (F.B2 _ _ he)⟩
theorem block_index_range (g d z x:M.Num)(hz:strict M z d)(hx:strict M x g):
    strict M (M.add (M.mul z g) x) (M.mul d g) := rect_bound HV s d g z x hz hx
theorem shifted_block_range (g d z x j:M.Num)(hz:strict M z d)(hx:strict M x g)
    (hj:strict M j (spanM M g)):
    strict M (M.add (blockM M g z x) j) (rowCount M g d) := by
  let F:=basic_facts M HV s
  unfold blockM rowCount
  rw [add_assoc F HV s]
  exact add_strict_left F HV s _ _ _ (rect_bound HV s _ _ _ _ (block_index_range HV s g d z x hz hx) hj)
theorem row_coverage (g d k:M.Num)(hk:strict M k (rowCount M g d)):
    k=M.zero ∨ (∃ x,strict M x g ∧ k=M.add M.one x) ∨
      ∃ z,strict M z d ∧ ∃ x,strict M x g ∧
      (k=blockM M g z x ∨ ∃ t,strict M t g ∧ ∃ j,strict M j (nv M 3) ∧
        k=M.add (accAddr M g z x t) j) := by
  let F:=basic_facts M HV s
  let base:=M.add M.one g
  by_cases hlt:strict M k base
  · by_cases hzero:k=M.zero
    · exact Or.inl hzero
    · obtain ⟨x,_,he⟩:=F.B12 k hzero
      have h1:k=M.add M.one x:=by rw [←he,add_comm F HV s M.one];rfl
      have hx:strict M x g:=strict_cancel_add_left F HV s M.one _ _ (by rwa [←h1])
      exact Or.inr (Or.inl ⟨x,hx,h1⟩)
  · have hbase:M.le base k:=by
      rcases F.B10 k base with h|h
      · by_cases he:k=base
        · rw [he];exact le_refl F _
        · exact False.elim (hlt ⟨h,he⟩)
      · exact h
    obtain ⟨u,hu⟩:=(le_difference F HV s base k).mp hbase
    have hub:strict M u (M.mul (M.mul d g) (spanM M g)) :=
      strict_cancel_add_left F HV s base _ _ (by change strict M (M.add base u) (rowCount M g d);rwa [hu])
    obtain ⟨v,hv,j,hj,he⟩:=rectangle_coverage M HV s (M.mul d g) (spanM M g) u (span_positive HV s g) hub
    have hg:g≠M.zero:=by
      intro hh
      rw [hh,F.B5] at hv
      exact hv.2 (F.B7 _ _ hv.1 (F.B9 _))
    obtain ⟨z,hz,x,hx,hv'⟩:=rectangle_coverage M HV s d g v hg hv
    have hkj:k=M.add (blockM M g z x) j:=by
      unfold blockM
      rw [←hu,he,hv']
      change M.add base (M.add (M.mul (M.add (M.mul z g) x) (spanM M g)) j)=M.add (M.add base (M.mul (M.add (M.mul z g) x) (spanM M g))) j
      exact (add_assoc F HV s _ _ _).symm
    refine Or.inr (Or.inr ⟨z,hz,x,hx,?_⟩)
    by_cases hjzero:j=M.zero
    · exact Or.inl (by rwa [hjzero,F.B3] at hkj)
    · obtain ⟨w,_,hw⟩:=F.B12 j hjzero
      have hww:strict M w (M.mul g (nv M 3)) := by
        rw [span_suc HV s,←hw] at hj
        exact ⟨le_of_suc_le_suc F _ _ hj.1,fun h=>hj.2 (congrArg (suc M) h)⟩
      obtain ⟨t,ht,i,hi,hw'⟩:=rectangle_coverage M HV s g (nv M 3) w
        (nv_ne F 3 0 (by decide)) hww
      refine Or.inr ⟨t,ht,i,hi,?_⟩
      rw [acc_expand HV s,←hw',hw]
      exact hkj
theorem shifted_block_unique (g z x z' x' a b:M.Num)
    (hx:strict M x g)(hx':strict M x' g)
    (ha:strict M a (spanM M g))(hb:strict M b (spanM M g))
    (he:M.add (blockM M g z x) a=M.add (blockM M g z' x') b):
    z=z' ∧ x=x' ∧ a=b := by
  let F:=basic_facts M HV s
  unfold blockM at he
  simp only [add_assoc F HV s] at he
  have hh:=add_cancel_left F HV s _ _ _ he
  have h:=add_cancel_left F HV s _ _ _ hh
  obtain ⟨hidx,hab⟩:=rect_unique_general F HV s _ _ _ _ _ ha hb h
  obtain ⟨hz,hx''⟩:=rect_unique_general F HV s _ _ _ _ _ hx hx' hidx
  exact ⟨hz,hx'',hab⟩
theorem start_rows_range (g d z x:M.Num)(hz:strict M z d)(hx:strict M x g):
    strict M (blockM M g z x) (rowCount M g d) := by
  let F:=basic_facts M HV s
  have h:=shifted_block_range HV s g d z x M.zero hz hx ⟨F.B9 _,(span_positive HV s g).symm⟩
  rwa [F.B3] at h
theorem group_row_range (g d z x t j:M.Num)(hz:strict M z d)(hx:strict M x g)
    (ht:strict M t g)(hj:strict M j (nv M 3)):
    strict M (M.add (accAddr M g z x t) j) (rowCount M g d) := by
  let F:=basic_facts M HV s
  rw [acc_expand HV s]
  exact shifted_block_range HV s g d z x _ hz hx (local_offset_range HV s g t j ht hj)
theorem group_rows_unique (g z x z' x' t t' j j':M.Num)
    (hx:strict M x g)(hx':strict M x' g)(ht:strict M t g)(ht':strict M t' g)
    (hj:strict M j (nv M 3))(hj':strict M j' (nv M 3))
    (he:M.add (accAddr M g z x t) j=M.add (accAddr M g z' x' t') j'):
    z=z' ∧ x=x' ∧ t=t' ∧ j=j' := by
  let F:=basic_facts M HV s
  rw [acc_expand HV s,acc_expand HV s] at he
  obtain ⟨hz,hx'',hoff⟩:=shifted_block_unique HV s g z x z' x' _ _ hx hx'
    (local_offset_range HV s g t j ht hj) (local_offset_range HV s g t' j' ht' hj') he
  obtain ⟨ht'',hj''⟩:=rect_unique_general F HV s _ _ _ _ _ hj hj' (F.B2 _ _ hoff)
  exact ⟨hz,hx'',ht'',hj''⟩
theorem base_le_block (g z x a:M.Num):
    M.le (M.add M.one g) (M.add (blockM M g z x) a) := by
  let F:=basic_facts M HV s
  unfold blockM
  rw [add_assoc F HV s (M.add M.one g)]
  exact F.B8 _ _
theorem initial_bound (g x:M.Num)(hx:strict M x g):
    strict M (M.add M.one x) (M.add M.one g) := by
  let F:=basic_facts M HV s
  exact add_strict_left F HV s _ _ _ hx
theorem key_positive (a:M.Num): M.add M.one a ≠ M.zero := by
  let F:=basic_facts M HV s
  intro he
  have h:=F.B8 M.one a
  rw [he] at h
  exact positive_one HV s (F.B7 _ _ h (F.B9 _))
theorem initial_ne_block (g x z y a:M.Num)(hx:strict M x g):
    M.add M.one x ≠ M.add (blockM M g z y) a := by
  let F:=basic_facts M HV s
  exact (strict_le_trans F HV s _ _ _ (initial_bound HV s g x hx) (base_le_block HV s g z y a)).2
universe u v
inductive RowLocation (M:Model.{u,v}) : Type u where
  | zero
  | initial (x:M.Num)
  | start (z x:M.Num)
  | step (z x t j:M.Num)
def LocValid (M:Model)(g d:M.Num):RowLocation M→Prop
  | .zero => True
  | .initial x => strict M x g
  | .start z x => strict M z d ∧ strict M x g
  | .step z x t j => strict M z d ∧ strict M x g ∧ strict M t g ∧ strict M j (nv M 3)
def LocKey (M:Model)(g:M.Num):RowLocation M→M.Num
  | .zero => M.zero
  | .initial x => M.add M.one x
  | .start z x => blockM M g z x
  | .step z x t j => M.add (accAddr M g z x t) j
theorem location_coverage (g d k:M.Num)(hk:strict M k (rowCount M g d)):
    ∃ L:RowLocation M,LocValid M g d L ∧ LocKey M g L=k := by
  rcases row_coverage HV s g d k hk with he|⟨x,hx,he⟩|⟨z,hz,x,hx,he|⟨t,ht,j,hj,he⟩⟩
  · exact ⟨.zero,True.intro,he.symm⟩
  · exact ⟨.initial x,hx,he.symm⟩
  · exact ⟨.start z x,⟨hz,hx⟩,he.symm⟩
  · exact ⟨.step z x t j,⟨hz,hx,ht,hj⟩,he.symm⟩
theorem location_range (g d:M.Num)(L:RowLocation M)(hL:LocValid M g d L):
    strict M (LocKey M g L) (rowCount M g d) := by
  let F:=basic_facts M HV s
  have hb:M.le (M.add M.one g) (rowCount M g d):=F.B8 _ _
  cases L with
  | zero =>
    have h:strict M M.zero (M.add M.one g):=⟨F.B9 _,(key_positive HV s g).symm⟩
    exact strict_le_trans F HV s _ _ _ h hb
  | initial x => exact strict_le_trans F HV s _ _ _ (initial_bound HV s g x hL) hb
  | start z x => exact start_rows_range HV s g d z x hL.1 hL.2
  | step z x t j => exact group_row_range HV s g d z x t j hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
theorem block_positive (g z x a:M.Num):
    M.add (blockM M g z x) a ≠ M.zero := by
  let F:=basic_facts M HV s
  intro he
  have h:=base_le_block HV s g z x a
  rw [he] at h
  exact key_positive HV s g (F.B7 _ _ h (F.B9 _))
theorem start_step_ne (g z x z' x' t j:M.Num)(hx:strict M x g)(hx':strict M x' g)
    (ht:strict M t g)(hj:strict M j (nv M 3)):
    blockM M g z x ≠ M.add (accAddr M g z' x' t) j := by
  let F:=basic_facts M HV s
  intro he
  rw [acc_expand HV s,←F.B3 (blockM M g z x)] at he
  obtain ⟨_,_,h⟩:=shifted_block_unique HV s g z x z' x' _ _ hx hx'
    ⟨F.B9 _,(span_positive HV s g).symm⟩ (local_offset_range HV s g t j ht hj) he
  exact F.B1 _ h.symm
theorem location_injective (g d:M.Num)(L R:RowLocation M)(hL:LocValid M g d L)
    (hR:LocValid M g d R)(he:LocKey M g L=LocKey M g R) : L=R := by
  let F:=basic_facts M HV s
  cases L with
  | zero =>
    cases R with
    | zero => rfl
    | initial x => exact False.elim (key_positive HV s x he.symm)
    | start z x =>
      exact False.elim (block_positive HV s g z x M.zero (by simpa only [F.B3] using he.symm))
    | step z x t j =>
      change M.zero=M.add (accAddr M g z x t) j at he
      rw [acc_expand HV s] at he
      exact False.elim (block_positive HV s g z x _ he.symm)
  | initial x =>
    cases R with
    | zero => exact False.elim (key_positive HV s x he)
    | initial y =>
      have hh:=add_cancel_left F HV s _ _ _ he
      exact congrArg RowLocation.initial hh
    | start z y =>
      exact False.elim (initial_ne_block HV s g x z y M.zero hL (by simpa only [F.B3] using he))
    | step z y t j =>
      change M.add M.one x=M.add (accAddr M g z y t) j at he
      rw [acc_expand HV s] at he
      exact False.elim (initial_ne_block HV s g x z y _ hL he)
  | start z x =>
    cases R with
    | zero => exact False.elim (block_positive HV s g z x M.zero (by simpa only [F.B3] using he))
    | initial y => exact False.elim (initial_ne_block HV s g y z x M.zero hR (by simpa only [F.B3] using he.symm))
    | start z' x' =>
      have hz0:strict M M.zero (spanM M g):=⟨F.B9 _,(span_positive HV s g).symm⟩
      obtain ⟨hz,hx,_⟩:=shifted_block_unique HV s g z x z' x' _ _ hL.2 hR.2 hz0 hz0 (by simpa only [F.B3] using he)
      subst z' x';rfl
    | step z' x' t j =>
      exact False.elim (start_step_ne HV s g z x z' x' t j hL.2 hR.2.1 hR.2.2.1 hR.2.2.2 he)
  | step z x t j =>
    cases R with
    | zero =>
      change M.add (accAddr M g z x t) j=M.zero at he
      rw [acc_expand HV s] at he
      exact False.elim (block_positive HV s g z x _ he)
    | initial y =>
      change M.add (accAddr M g z x t) j=M.add M.one y at he
      rw [acc_expand HV s] at he
      exact False.elim (initial_ne_block HV s g y z x _ hR he.symm)
    | start z' x' =>
      exact False.elim (start_step_ne HV s g z' x' z x t j hR.2 hL.2.1 hL.2.2.1 hL.2.2.2 he.symm)
    | step z' x' t' j' =>
      obtain ⟨hz,hx,ht,hj⟩:=group_rows_unique HV s g z x z' x' t t' j j'
        hL.2.1 hR.2.1 hL.2.2.1 hR.2.2.1 hL.2.2.2 hR.2.2.2 he
      subst z' x' t' j';rfl
theorem initM_le_base (g x:M.Num)(hx:strict M x g): M.le (initM M x) (M.add M.one g) := by
  let F:=basic_facts M HV s
  have hb:=suc_le_of_strict F _ _ (initial_bound HV s g x hx)
  unfold initM at *
  have hn : M.add (nv M 2) x=suc M (M.add M.one x) := by
    have h1:nv M 1=M.one:=zero_add F HV s _
    rw [nv_suc (M:=M) 1,h1,suc_add F HV s]
  rwa [hn]
theorem finalM_le_count (g d z x:M.Num)(hz:strict M z d)(hx:strict M x g):
    M.le (finalM M g z x) (rowCount M g d) := by
  let F:=basic_facts M HV s
  unfold finalM blockM rowCount
  rw [add_assoc F HV s (M.add M.one g),←suc_mul F HV s]
  exact add_le_add_left F HV s _ _ _
    (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ (block_index_range HV s g d z x hz hx)))
theorem finalM_le_next_block (g p y x:M.Num)(hy:strict M y g):
    M.le (finalM M g p y) (blockM M g (suc M p) x) := by
  let F:=basic_facts M HV s
  have h:=rect_inside_general F HV s p p y g (le_refl F _) hy
  have h':M.le (suc M (M.add (M.mul p g) y)) (M.add (M.mul (suc M p) g) x):=
    le_trans F HV s _ _ _ (suc_le_of_strict F _ _ h) (F.B8 _ _)
  unfold finalM blockM
  rw [add_assoc F HV s (M.add M.one g),←suc_mul F HV s]
  exact add_le_add_left F HV s _ _ _ (mul_mono F HV s _ _ _ h')
theorem prevWire_le_block (g z x t b:M.Num)(ht:strict M t g)(hb:PrevWire M g z t b):
    M.le b (blockM M g z x) := by
  let F:=basic_facts M HV s
  rcases hb with ⟨hz,he⟩|⟨p,hp,he,hb⟩
  · subst z b
    exact le_trans F HV s _ _ _ (initM_le_base HV s g t ht) (F.B8 _ _)
  · subst z b
    exact finalM_le_next_block HV s g p t x ht
theorem accAddr_le_final (g z x t:M.Num)(ht:M.le t g):
    M.le (accAddr M g z x t) (finalM M g z x) := by
  let F:=basic_facts M HV s
  unfold accAddr finalM spanM suc
  rw [add_assoc F HV s]
  exact add_le_add_left F HV s _ _ _ (add_le_add_left F HV s _ _ _
    (mul_mono_left F HV s _ _ _ ht))
theorem accAddr_successor (g z x t:M.Num):
    accAddr M g z x (suc M t)=suc M (suc M (suc M (accAddr M g z x t))) := by
  let F:=basic_facts M HV s
  unfold accAddr
  rw [F.B6,←add_assoc F HV s]
  simp only [nv,ATGPaperIIIModEntail.numValue,suc,zero_add F HV s,←add_assoc F HV s]
theorem accAddr_at_final (g z x:M.Num):
    accAddr M g z x g=finalM M g z x := by
  let F:=basic_facts M HV s
  unfold accAddr finalM spanM suc
  rw [add_assoc F HV s]
theorem block_lt_acc (g z x t:M.Num):strict M (blockM M g z x) (accAddr M g z x t) := by
  let F:=basic_facts M HV s
  unfold accAddr
  exact strict_le_trans F HV s _ _ _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩ (F.B8 _ _)
theorem maskedWire_lt_acc (E:M.Str)(g z x t b:M.Num)(mode:Bool)(ht:strict M t g)
    (hb:MaskedWire M E g z x t b mode):strict M b (accAddr M g z x t) := by
  let F:=basic_facts M HV s
  have hle:M.le b (blockM M g z x) := by
    rcases hb with ⟨_,hp⟩|⟨_,he⟩
    · exact prevWire_le_block HV s g z x t b ht hp
    · cases mode
      · change b=M.one at he
        subst b
        exact le_trans F HV s _ _ _ (F.B8 _ _) (F.B8 _ _)
      · change b=M.zero at he
        subst b
        exact F.B9 _
  exact le_strict_trans F HV s _ _ _ hle (block_lt_acc HV s g z x t)
end ATG.PaperIVMCVPAddress1097

