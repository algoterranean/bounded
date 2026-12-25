import PaperIVBalancedGatePin1083

namespace ATG.PaperIVBalanced1083
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082

def Pinned (M : Model) (r m z t : M.Num) (s : SEnv M) (W : M.Str) : Prop :=
  GateWitness M r m s W ∧ ¬M.bit z W ∧ M.bit t W

def PinnedSource (M : Model) (r m z t : M.Num) (s q : SEnv M) : Prop :=
  AppTable M r m z t (s 0) (q 0) ∧ AppTable M r m z M.zero (s 1) (q 1) ∧
  AppTable M r m z z (s 2) (q 2) ∧
  (∀ k,strict M k (pinRows M m)→(M.bit k (q 3) ↔ strict M k m ∧ M.bit k (s 3)))

theorem pin_source_exists (M : Model) (HV : Satisfies M V0.Axiom) (r m z t : M.Num)
    (s : SEnv M) (hz:M.le z r) (ht:M.le t r) : ∃ q,PinnedSource M r m z t s q := by
  let F:=basic_facts M HV s
  obtain ⟨A,hA⟩:=appendTable_exists M HV r m z t (s 0) hz ht
  obtain ⟨B,hB⟩:=appendTable_exists M HV r m z M.zero (s 1) hz (F.B9 _)
  obtain ⟨C,hC⟩:=appendTable_exists M HV r m z z (s 2) hz hz
  obtain ⟨D,hD⟩:=appendTag_exists M HV m (s 3)
  refine ⟨fun j=>if j=0 then A else if j=1 then B else if j=2 then C else D,?_⟩
  simpa [PinnedSource] using And.intro hA (And.intro hB (And.intro hC hD))

theorem pin_old_lt (M : Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (k m:M.Num)
    (hk:strict M k m) : strict M k (pinRows M m) := by
  let F:=basic_facts M HV s
  have hs := le_suc F m m (le_refl F _)
  exact strict_le_trans F HV s _ _ _ hk (le_trans F HV s _ _ _ hs (le_suc F _ _ (le_refl F _)))

theorem pin_tags (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m:M.Num) :
    strict M m (pinRows M m) ∧ strict M (suc M m) (pinRows M m) ∧ ¬strict M (suc M m) m := by
  let F:=basic_facts M HV s
  have hs : strict M m (suc M m):=⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩
  have ht : strict M (suc M m) (pinRows M m):=⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩
  exact ⟨strict_le_trans F HV s _ _ _ hs ht.1,ht,fun h=>hs.2 (F.B7 _ _ hs.1 h.1)⟩

theorem pin_triples (M : Model) (HV : Satisfies M V0.Axiom) (r m z t : M.Num)
    (s q : SEnv M) (h : PinnedSource M r m z t s q) :
    (∀ k,strict M k m→∀ a b c,M.le a r→M.le b r→M.le c r→
      (Triple M r k a b c q ↔ Triple M r k a b c s)) ∧
    (∀ a b c,M.le a r→M.le b r→M.le c r→(Triple M r m a b c q ↔ a=z ∧ b=z ∧ c=z)) ∧
    (∀ a b c,M.le a r→M.le b r→M.le c r→(Triple M r (suc M m) a b c q ↔ a=t ∧ b=M.zero ∧ c=z)) := by
  let F:=basic_facts M HV s
  obtain ⟨hA,hB,hC,hD⟩:=h
  obtain ⟨hm,hs,hns⟩:=pin_tags M HV s m
  refine ⟨?_,?_,?_⟩
  · intro k hk a b c ha hb hc
    have hkk := pin_old_lt M HV s k m hk
    have hne : k≠suc M m := by
      intro he; subst k;exact hns hk
    unfold Triple
    rw [hA k hkk a ha,hB k hkk b hb,hC k hkk c hc]
    simp [hk,hk.2,hne]
  · intro a b c ha hb hc
    unfold Triple
    rw [hA m hm a ha,hB m hm b hb,hC m hm c hc]
    simp [strict,neq_suc_self F m]
  · intro a b c ha hb hc
    unfold Triple
    rw [hA _ hs a ha,hB _ hs b hb,hC _ hs c hc]
    simp [hns,Ne.symm (neq_suc_self F m)]

theorem pinned_source_wf (M : Model) (HV:Satisfies M V0.Axiom) (r m z t:M.Num) (s q:SEnv M)
    (hz:M.le z r) (ht:M.le t r) (hWF:GateWF M r m s) (h:PinnedSource M r m z t s q) :
    GateWF M r (pinRows M m) q := by
  let F:=basic_facts M HV s
  obtain ⟨ho,hm,hs⟩:=pin_triples M HV r m z t s q h
  intro k hk
  rcases pin_row_cases M HV s k m hk with hk'|rfl|rfl
  · obtain ⟨a,b,c,ha,hb,hc,htr,hun⟩:=hWF k hk'
    exact ⟨a,b,c,ha,hb,hc,(ho k hk' a b c ha hb hc).mpr htr,
      fun a' b' c' ha' hb' hc' htr'=>hun a' b' c' ha' hb' hc' ((ho k hk' a' b' c' ha' hb' hc').mp htr')⟩
  · exact ⟨z,z,z,hz,hz,hz,(hm z z z hz hz hz).mpr ⟨rfl,rfl,rfl⟩,
      fun a b c ha hb hc htr=>(hm a b c ha hb hc).mp htr⟩
  · exact ⟨t,M.zero,z,ht,F.B9 _,hz,(hs t M.zero z ht (F.B9 _) hz).mpr ⟨rfl,rfl,rfl⟩,
      fun a b c ha hb hc htr=>(hs a b c ha hb hc).mp htr⟩

theorem pinned_witness_iff (M:Model) (HV:Satisfies M V0.Axiom) (r m z t:M.Num) (s q:SEnv M)
    (hz:M.le z r) (ht:M.le t r) (h:PinnedSource M r m z t s q) (W:M.Str) :
    GateWitness M r (pinRows M m) q W ↔ Pinned M r m z t s W := by
  let F:=basic_facts M HV s
  obtain ⟨ho,hm,hs⟩:=pin_triples M HV r m z t s q h
  obtain ⟨hml, hsl, hn⟩:=pin_tags M HV s m
  have htag := h.2.2.2
  have htag0 : ¬M.bit m (q 3) := by
    intro hh; exact ((htag m hml).mp hh).1.2 rfl
  have htag1 : ¬M.bit (suc M m) (q 3) := fun hh=>hn ((htag _ hsl).mp hh).1
  have hold (k:M.Num) (hk:strict M k m) (a b c:M.Num) :
      GateSem M k a b c q W ↔ GateSem M k a b c s W := by
    unfold GateSem
    have he := htag k (pin_old_lt M HV s k m hk)
    simp only [hk,true_and] at he
    by_cases hh:M.bit k (s 3)
    · simp [hh,he.mpr hh]
    · have hq : ¬M.bit k (q 3) := fun hq=>hh (he.mp hq)
      simp [hh,hq]
  constructor
  · rintro ⟨hl,hv⟩
    have hz0 := hv m hml z z z hz hz hz ((hm z z z hz hz hz).mpr ⟨rfl,rfl,rfl⟩)
    have htz := hv _ hsl t M.zero z ht (F.B9 _) hz ((hs t M.zero z ht (F.B9 _) hz).mpr ⟨rfl,rfl,rfl⟩)
    have hz' : ¬M.bit z W := by simpa [GateSem,htag0,Xor] using hz0
    have ht' : M.bit t W := by simpa [GateSem,htag1,Xor,hz',hl.2.2] using htz
    exact ⟨⟨hl,fun k hk a b c ha hb hc htr=>(hold k hk a b c).mp
      (hv k (pin_old_lt M HV s k m hk) a b c ha hb hc ((ho k hk a b c ha hb hc).mpr htr))⟩,hz',ht'⟩
  · rintro ⟨⟨hl,hv⟩,hz',ht'⟩
    refine ⟨hl,?_⟩
    intro k hk a b c ha hb hc htr
    rcases pin_row_cases M HV s k m hk with hk'|rfl|rfl
    · exact (hold k hk' a b c).mpr (hv k hk' a b c ha hb hc ((ho k hk' a b c ha hb hc).mp htr))
    · obtain ⟨rfl,rfl,rfl⟩:=(hm a b c ha hb hc).mp htr
      simp [GateSem,htag0,Xor,hz']
    · obtain ⟨rfl,rfl,rfl⟩:=(hs a b c ha hb hc).mp htr
      simp [GateSem,htag1,Xor,hz',ht',hl.2.2]

theorem pinned_sparse_reduction (M : Model) (HV : Satisfies M V0.Axiom) (r m z t : M.Num)
    (s : SEnv M) (hz:M.le z r) (ht:M.le t r) (hWF : GateWF M r m s) :
    ∃ q I rp O,PinnedSource M r m z t s q ∧ GateWord M r (pinRows M m) q I ∧
      suc M rp=rectAreaM M r (pinRows M m) ∧ EmittedWord M r (pinRows M m) I O ∧
      Eval M (numEnv rp (outRowsM M r (pinRows M m))) (strEnv O O) sparseInput ∧
      (Holds M (numEnv rp (outRowsM M r (pinRows M m))) (fun _=>O) sparseRankOnly ↔
        ∃ W,Pinned M r m z t s W) := by
  obtain ⟨q,hq⟩:=pin_source_exists M HV r m z t s hz ht
  obtain ⟨I,rp,O,hI,hD,hE,_,hs,he⟩:=uniform_gate_sparse_reduction M HV r (pinRows M m) q
    (pinned_source_wf M HV r m z t s q hz ht hWF hq)
  refine ⟨q,I,rp,O,hq,hI,hD,hE,hs,he.trans ?_⟩
  exact exists_congr (pinned_witness_iff M HV r m z t s q hz ht hq)

end ATG.PaperIVBalanced1083
