import PaperIIIActualProfileOrder

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterGrant
noncomputable section

theorem finitePrime_axioms_mono (P:Finset Nat) {s t:Nat→ℝ} {b c:ℝ}
    (h:∀ r∈P,s r≤t r) (hb:b≤c) :
    ∀ z,finitePrimeCut P s b z→finitePrimeCut P t c z := by
  intro z hz
  rcases hz with hv|⟨r,hr,a,d,k,ha,hd,had,hrate,rfl⟩|⟨a,d,ha,hd,had,hrate,rfl⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl ⟨r,hr,a,d,k,ha,hd,had,hrate.trans_le (h r hr),rfl⟩)
  · exact Or.inr (Or.inr ⟨a,d,ha,hd,had,hrate.trans_le hb,rfl⟩)

/-- Actual finite proofs commute with directed increasing open cuts.
    The upper-bound and cofinal assumptions are precisely the strict
    rational-cut consequences of a coordinatewise supremum. -/
theorem finitePrime_directed_union {ι:Type} [Nonempty ι]
    (P:Finset Nat) (s:ι→Nat→ℝ) (b:ι→ℝ) (S:Nat→ℝ) (B:ℝ)
    (hmono:∀ i, (∀ r∈P,s i r≤S r) ∧ b i≤B)
    (hcof:∀ r∈P,∀ x:ℝ,x<S r→∃ i,x<s i r)
    (hBcof:∀ x:ℝ,x<B→∃ i,x<b i)
    (hdir:∀ i j,∃ k,(∀ r∈P,s i r≤s k r ∧ s j r≤s k r) ∧
      b i≤b k ∧ b j≤b k)
    (z:FullFormula) :
    Provable (finitePrimeCut P S B) z ↔ ∃ i,Provable (finitePrimeCut P (s i) (b i)) z := by
  have axCof : ∀ w,finitePrimeCut P S B w→∃ i,finitePrimeCut P (s i) (b i) w := by
    intro w hw
    rcases hw with hv|⟨r,hr,a,d,k,ha,hd,had,hrate,rfl⟩|⟨a,d,ha,hd,had,hrate,rfl⟩
    · exact ⟨Classical.choice inferInstance,Or.inl hv⟩
    · obtain ⟨i,hi⟩:=hcof r hr _ hrate
      exact ⟨i,Or.inr (Or.inl ⟨r,hr,a,d,k,ha,hd,had,hi,rfl⟩)⟩
    · obtain ⟨i,hi⟩:=hBcof _ hrate
      exact ⟨i,Or.inr (Or.inr ⟨a,d,ha,hd,had,hi,rfl⟩)⟩
  have listCof : ∀ (L:List FullFormula), (∀ w∈L,finitePrimeCut P S B w) →
      ∃ i,∀ w∈L,finitePrimeCut P (s i) (b i) w := by
    intro L
    induction L with
    | nil => exact fun _=>⟨Classical.choice inferInstance,by simp⟩
    | cons w L ih =>
      intro H
      obtain ⟨i,hi⟩:=axCof w (H w (by simp))
      obtain ⟨j,hj⟩:=ih (fun v hv=>H v (by simp [hv]))
      obtain ⟨k,hk,hbi,hbj⟩:=hdir i j
      refine ⟨k,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact finitePrime_axioms_mono P (fun r hr=>(hk r hr).1) hbi _ hi
      · exact finitePrime_axioms_mono P (fun r hr=>(hk r hr).2) hbj _ (hj _ hv)
  constructor
  · intro H
    obtain ⟨L,hL,hder⟩:=derives_finite_support H
    obtain ⟨i,hi⟩:=listCof L hL
    exact ⟨i,derives_replace (fun w hw=>.axiomOf (hi w hw)) hder⟩
  · rintro ⟨i,hi⟩
    exact derives_mono (finitePrime_axioms_mono P (hmono i).1 (hmono i).2) hi

theorem actualCut_directed_union {ι:Type} [Nonempty ι]
    (T:Theory) (F:ι→Theory) (G:Nat→Nat→FullFormula)
    (H:∀ z,Provable T z↔∃ i,Provable (F i) z) :
    actualCut T G=sSup (Set.range (fun i=>actualCut (F i) G)) := by
  have bdd : BddAbove (Set.range (fun i=>actualCut (F i) G)) :=
    ⟨1,by rintro x ⟨i,rfl⟩; exact (actualCut_bounds (F i) G).2⟩
  have nonempty : (Set.range (fun i=>actualCut (F i) G)).Nonempty := Set.range_nonempty _
  apply le_antisymm
  · apply csSup_le (provedRates_nonempty T G)
    intro x hx
    rcases hx with rfl|⟨a,d,ha,had,rfl,hp⟩
    · let i:ι:=Classical.choice inferInstance
      exact (actualCut_bounds (F i) G).1.trans (le_csSup bdd ⟨i,rfl⟩)
    · obtain ⟨i,hi⟩:=(H _).mp hp
      have hlo:rate a d≤actualCut (F i) G:=le_csSup (provedRates_bdd (F i) G)
        (Or.inr ⟨a,d,ha,had,rfl,hi⟩)
      exact hlo.trans (le_csSup bdd ⟨i,rfl⟩)
  · apply csSup_le nonempty
    rintro x ⟨i,rfl⟩
    exact actualCut_mono (fun z hz=>(H z).mpr ⟨i,hz⟩)

/-- Canonical closed resource profile preserves proper directed suprema:
    each actual coordinate and the B cut equals the corresponding
    supremum over the entire directed family of literal sources. -/
theorem finitePrime_directed_profile {ι:Type} [Nonempty ι]
    (P:Finset Nat) (s:ι→Nat→ℝ) (b:ι→ℝ) (S:Nat→ℝ) (B:ℝ)
    (hmono:∀ i, (∀ r∈P,s i r≤S r) ∧ b i≤B)
    (hcof:∀ r∈P,∀ x:ℝ,x<S r→∃ i,x<s i r)
    (hBcof:∀ x:ℝ,x<B→∃ i,x<b i)
    (hdir:∀ i j,∃ k,(∀ r∈P,s i r≤s k r ∧ s j r≤s k r) ∧ b i≤b k ∧ b j≤b k) :
    (∀ r,profileMod (finitePrimeCut P S B) r=
      sSup (Set.range (fun i=>profileMod (finitePrimeCut P (s i) (b i)) r))) ∧
      profileB (finitePrimeCut P S B)=sSup (Set.range (fun i=>profileB (finitePrimeCut P (s i) (b i)))) := by
  have H:=finitePrime_directed_union P s b S B hmono hcof hBcof hdir
  exact ⟨fun r=>actualCut_directed_union _ _ _ H,actualCut_directed_union _ _ _ H⟩

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.finitePrime_axioms_mono
#print axioms ATGPaperIIIActualMixedCut.finitePrime_directed_union
#print axioms ATGPaperIIIActualMixedCut.actualCut_directed_union
#print axioms ATGPaperIIIActualMixedCut.finitePrime_directed_profile
