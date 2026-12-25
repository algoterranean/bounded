import PaperIIIMCVPNand

namespace ATGPaperIIIMCVPNandRows
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open PaperI.NativeFormula ATG.GuardedResourcePrograms ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFWires ATGPaperIIIMCVPDNFIteration ATGPaperIIIMCVPNand

def Pos (M : Model) (Y : M.Str) (z j : M.Num) := RowBit M Y z (railM M j 0)
def Neg (M : Model) (Y : M.Str) (z j : M.Num) := RowBit M Y z (railM M j 1)

def Wiring (M : Model) (n : NEnv M) (s : SEnv M) : Prop :=
  ∀ z,M.le z (n 1)→∀ j,strict M j (n 2)→
    (∃ a,strict M a (n 2) ∧ ∀ u,strict M u (n 2)→(Wire M (s 0) z j u ↔ u=a)) ∧
    (∃ b,strict M b (n 2) ∧ ∀ u,strict M u (n 2)→(Wire M (s 1) z j u ↔ u=b))

theorem actual_nand_rows (M : Model) (HV : Satisfies M V0.Axiom) (hTV : Satisfies M TV0Axiom)
    (n : NEnv M) (s : SEnv M) (hg : n 0=nandWidth M (n 2))
    (hw : Wiring M n s) :
    ∃ Y : M.Str,
      (∀ j,strict M j (n 2)→(Pos M Y M.zero j ↔ M.bit j (s 2)) ∧ (Neg M Y M.zero j ↔ ¬M.bit j (s 2))) ∧
      ∀ z,M.le z (n 1)→∀ j,strict M j (n 2)→∀ a b,strict M a (n 2)→strict M b (n 2)→
        Wire M (s 0) z j a→Wire M (s 1) z j b→
        (Pos M Y (suc M z) j ↔ Neg M Y z a ∨ Neg M Y z b) ∧
        (Neg M Y (suc M z) j ↔ Pos M Y z a ∧ Pos M Y z b) := by
  let F := basic_facts M HV s
  obtain ⟨Y,hI,hStep⟩ := actual_DNF_iteration M HV hTV nandAnd nandOr nandInit n s
  have hr (u : M.Num) (hu : strict M u (n 2)) (k : Nat) (hk : k≤3) :
      strict M (railM M u k) (n 0) := hg.symm ▸ rail_bound F HV s (n 2) u hu k hk
  refine ⟨Y,?_,?_⟩
  · intro j hj
    unfold Pos Neg
    rw [hI _ (hr j hj 0 (by decide)),hI _ (hr j hj 1 (by decide)),nandInit_sem,nandInit_sem]
    constructor
    · constructor
      · rintro ⟨i,_,⟨he,h⟩|⟨he,h⟩⟩
        · have hi := (rail_eq F HV s _ _ _ _ he).1
          subst i; exact h
        · exact False.elim (by have := (rail_eq F HV s _ _ _ _ he).2; omega)
      · intro h; exact ⟨j,hj,Or.inl ⟨rfl,h⟩⟩
    · constructor
      · rintro ⟨i,_,⟨he,h⟩|⟨he,h⟩⟩
        · exact False.elim (by have := (rail_eq F HV s _ _ _ _ he).2; omega)
        · have hi := (rail_eq F HV s _ _ _ _ he).1
          subst i; exact h
      · intro h; exact ⟨j,hj,Or.inr ⟨rfl,h⟩⟩
  · intro z hz j hj a b ha hb hA hB
    obtain ⟨⟨l,hl,hL⟩,⟨r,hR,hrW⟩⟩ := hw z hz j hj
    have ea := (hL a ha).mp hA
    have eb := (hrW b hb).mp hB
    subst l r
    have H0 : (∀ u,strict M u (n 0)→Edge M nandAnd n s z u (railM M j 0)→RowBit M Y z u) ↔ Neg M Y z a := by
      constructor
      · intro h
        exact h _ (hr a ha 1 (by decide)) ((and_at_zero F HV s n z _ j hj).mpr ⟨a,ha,hA,rfl⟩)
      · intro h u hu he
        obtain ⟨v,hv,hw',heq⟩ := (and_at_zero F HV s n z u j hj).mp he
        have ee := (hL v hv).mp hw'
        subst v u; exact h
    have H1 : (∀ u,strict M u (n 0)→Edge M nandAnd n s z u (railM M j 1)→RowBit M Y z u) ↔ Neg M Y z b := by
      constructor
      · intro h
        exact h _ (hr b hb 1 (by decide)) ((and_at_one F HV s n z _ j hj).mpr ⟨b,hb,hB,rfl⟩)
      · intro h u hu he
        obtain ⟨v,hv,hw',heq⟩ := (and_at_one F HV s n z u j hj).mp he
        have ee := (hrW v hv).mp hw'
        subst v u; exact h
    have H2 : (∀ u,strict M u (n 0)→Edge M nandAnd n s z u (railM M j 2)→RowBit M Y z u) ↔
        Pos M Y z a ∧ Pos M Y z b := by
      constructor
      · intro h
        exact ⟨h _ (hr a ha 0 (by decide)) ((and_at_two F HV s n z _ j hj).mpr ⟨a,ha,Or.inl hA,rfl⟩),
          h _ (hr b hb 0 (by decide)) ((and_at_two F HV s n z _ j hj).mpr ⟨b,hb,Or.inr hB,rfl⟩)⟩
      · intro h u hu he
        obtain ⟨v,hv,hw',heq⟩ := (and_at_two F HV s n z u j hj).mp he
        rcases hw' with hw'|hw'
        · have ee := (hL v hv).mp hw'; subst v u; exact h.1
        · have ee := (hrW v hv).mp hw'; subst v u; exact h.2
    -- Exactly the two positive OR clauses and one negative conjunction.
    constructor
    · unfold Pos
      rw [hStep z hz _ (hr j hj 0 (by decide))]
      constructor
      · rintro ⟨c,hc,he,hc'⟩
        rcases (or_at_zero F HV s n z c j hj).mp he with he|he <;> subst c
        · exact Or.inl (H0.mp hc')
        · exact Or.inr (H1.mp hc')
      · rintro (h|h)
        · exact ⟨_,hr j hj 0 (by decide),(or_at_zero F HV s n z _ j hj).mpr (Or.inl rfl),H0.mpr h⟩
        · exact ⟨_,hr j hj 1 (by decide),(or_at_zero F HV s n z _ j hj).mpr (Or.inr rfl),H1.mpr h⟩
    · unfold Neg
      rw [hStep z hz _ (hr j hj 1 (by decide))]
      constructor
      · rintro ⟨c,hc,he,hc'⟩
        have ee := (or_at_one F HV s n z c j hj).mp he
        subst c; exact H2.mp hc'
      · intro h
        exact ⟨_,hr j hj 2 (by decide),(or_at_one F HV s n z _ j hj).mpr rfl,H2.mpr h⟩

def complementary : Formula :=
  let z:=free 0
  let w:=free 1
  (all w fun j=>imp (lt j w)
    (iff (bit (pairE (twice z) (rail j 0)) 0)
      (PaperI.NativeFormula.not (bit (pairE (twice z) (rail j 1)) 0)))) 0

theorem complementary_sem (M : Model) (Y : M.Str) (z w : M.Num) :
    Eval M (push z (fun _=>w)) (fun _=>Y) complementary ↔
    ∀ j,strict M j w→(Pos M Y z j ↔ ¬Neg M Y z j) := by
  simp only [complementary,all,imp,lt,iff,twice,rail,free,
    Eval,evalTerm,push,Pos,Neg,RowBit,railM,evenM]
  exact ⟨fun h j hj=>⟨(h j hj.1 hj).1,(h j hj.1 hj).2⟩,fun h j _ hj=>⟨(h j hj).1,(h j hj).2⟩⟩

/-- A single literal MCVP history provides both dual rails, and bounded
    induction on the actual paired rows proves complement at every stage.
    The resulting positive rails evaluate a genuine layered NAND circuit
    with arbitrary nonstandard depth and width. -/
theorem actual_nand_iteration (M : Model) (HV : Satisfies M V0.Axiom) (hTV : Satisfies M TV0Axiom)
    (n : NEnv M) (s : SEnv M) (hg : n 0=nandWidth M (n 2))
    (hw : Wiring M n s) :
    ∃ Y : M.Str,
      (∀ j,strict M j (n 2)→(Pos M Y M.zero j ↔ M.bit j (s 2))) ∧
      (∀ z,M.le z (suc M (n 1))→∀ j,strict M j (n 2)→(Pos M Y z j ↔ ¬Neg M Y z j)) ∧
      ∀ z,M.le z (n 1)→∀ j,strict M j (n 2)→∀ a b,strict M a (n 2)→strict M b (n 2)→
        Wire M (s 0) z j a→Wire M (s 1) z j b→
        (Pos M Y (suc M z) j ↔ ¬(Pos M Y z a ∧ Pos M Y z b)) := by
  classical
  let F := basic_facts M HV s
  obtain ⟨Y,h0,hstep⟩ := actual_nand_rows M HV hTV n s hg hw
  have hAll : ∀ z,M.le z (suc M (n 1))→∀ j,strict M j (n 2)→(Pos M Y z j ↔ ¬Neg M Y z j) := by
    intro z hz
    apply (complementary_sem M Y z (n 2)).mp
    apply bounded_induction F HV complementary (fun _=>n 2) (fun _=>Y) z
    · apply (complementary_sem M Y M.zero (n 2)).mpr
      intro j hj
      obtain ⟨hP,hN⟩ := h0 j hj
      rw [hP,hN]
      exact Classical.not_not.symm
    · intro t ht ht'
      have htz := strict_le_trans F HV s _ _ _ ht hz
      have htr := (F.B11 _ _).mpr htz
      have old := (complementary_sem M Y t (n 2)).mp ht'
      apply (complementary_sem M Y (suc M t) (n 2)).mpr
      intro j hj
      obtain ⟨⟨a,ha,hA⟩,⟨b,hb,hB⟩⟩ := hw t htr j hj
      obtain ⟨hP,hN⟩ := hstep t htr j hj a b ha hb ((hA a ha).mpr rfl) ((hB b hb).mpr rfl)
      rw [hP,hN,old a ha,old b hb]
      tauto
  refine ⟨Y,fun j hj=>(h0 j hj).1,hAll,?_⟩
  intro z hz j hj a b ha hb hA hB
  obtain ⟨hP,hN⟩ := hstep z hz j hj a b ha hb hA hB
  rw [hAll _ (suc_le_suc F _ _ hz) j hj,hN]

end ATGPaperIIIMCVPNandRows
#print axioms ATGPaperIIIMCVPNandRows.actual_nand_rows
#print axioms ATGPaperIIIMCVPNandRows.complementary_sem
#print axioms ATGPaperIIIMCVPNandRows.actual_nand_iteration
