import PaperIIIActualProfile

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterGrant
noncomputable section

theorem profileMod_mono {T U:Theory} (H:∀ z,Provable T z→Provable U z) (r:Nat) :
    profileMod T r≤profileMod U r := actualCut_mono H

theorem profileB_mono {T U:Theory} (H:∀ z,Provable T z→Provable U z) :
    profileB T≤profileB U := actualCut_mono H

/-- Actual general resource is bounded by every fixed positive modular
    resource, independently of which finite prime axes the source lists. -/
theorem profileB_le_mod (T:Theory) (HV:∀ z,V0.Axiom z→T z) (r:Nat) (hr:0<r) :
    profileB T≤profileMod T r := by
  apply csSup_le (provedRates_nonempty T BGrant)
  intro x hx
  apply le_csSup (provedRates_bdd T (fun a d=>guardedNativeGrant a d r))
  rcases hx with rfl|⟨a,d,ha,had,rfl,hp⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a,d,ha,had,rfl,B_provable_mod T HV r a d hr ha hp⟩

/-- Exact order by target actual profile. The literal finite-prime
    source is below another theory precisely when every original
    resource coordinate is below the other theory's provability cut. -/
theorem finitePrime_order_profile (P:Finset Nat) (s:Nat→ℝ) (b:ℝ) (U:Theory)
    (hP:∀ r∈P,Nat.Prime r) (hs:∀ r∈P,0≤s r ∧ s r≤1) (hb:0≤b) (hb1:b≤1)
    (HV:∀ z,V0.Axiom z→Provable U z) :
    (∀ z,Provable (finitePrimeCut P s b) z→Provable U z) ↔
    (∀ r∈P,s r≤profileMod U r) ∧ b≤profileB U := by
  constructor
  · intro H
    exact ⟨fun r hr=>(profile_extensive_mod P s b r hr (hs r hr).1 (hs r hr).2).trans
      (profileMod_mono H r),(profile_extensive_B P s b hb hb1).trans (profileB_mono H)⟩
  · rintro ⟨Hm,Hb⟩ z hz
    apply derives_replace _ hz
    intro w hw
    rcases hw with hv|⟨r,hr,a,d,k,ha,hd,had,hrate,rfl⟩|⟨a,d,ha,hd,had,hrate,rfl⟩
    · exact HV _ hv
    · have hp:0<r:=(hP r hr).pos
      have hM:∀ M : Model.{0,0},Satisfies M U→Satisfies M V0.Axiom :=
        fun M HM v hv=>(literal_complete U v).mp (HV v hv) M HM
      have weaken : ∀ a d c e:Nat,0<d→a*e≤c*d→Provable U (guardedNativeGrant c e r)→
          Provable U (guardedNativeGrant a d r) := by
        intro a d c e hd hc H
        apply (literal_complete _ _).mpr
        intro M HM
        exact ATGPaperIIICNBareNative.pureNative_order M (hM M HM) r a d c e hp hd hc
          ((literal_complete _ _).mp H M HM)
      have Hbase:=actualCut_below U (fun a d=>guardedNativeGrant a d r) weaken ha hd
        (hrate.trans_le (Hm r hr))
      apply (literal_complete _ _).mpr
      intro M HM
      exact (ATGPaperIIICNBareNative.pureNative_power M (hM M HM) r k a d hp).mpr
        ((literal_complete _ _).mp Hbase M HM)
    · have weaken : ∀ a d c e:Nat,0<d→a*e≤c*d→Provable U (BGrant c e)→Provable U (BGrant a d) := by
        intro a d c e hd hc H
        apply (literal_complete _ _).mpr
        intro M HM
        exact ATGPaperIIIInterpreterStageOrder.B_grant_order M
          (fun v hv=>(literal_complete U v).mp (HV v hv) M HM) a d c e hd hc
          ((literal_complete _ _).mp H M HM)
      exact actualCut_below U BGrant weaken ha hd (hrate.trans_le Hb)

/-- Equality of the literal abstracted resource profile under closure,
    not just equality of one chosen finite set of probes. -/
theorem finitePrime_profile_idempotent (P:Finset Nat) (s:Nat→ℝ) (b:ℝ)
    (hP:∀ r∈P,Nat.Prime r) (hs:∀ r∈P,0≤s r ∧ s r≤1) (hb:0≤b) (hb1:b≤1) :
    let T:=finitePrimeCut P s b
    let U:=finitePrimeCut P (profileMod T) (profileB T)
    (∀ r,profileMod U r=profileMod T r) ∧ profileB U=profileB T := by
  dsimp only
  constructor
  · intro r
    apply le_antisymm
    · exact profileMod_mono (fun z h=>(finitePrime_profile_eq P s b hP hs hb hb1 z).mpr h) r
    · exact profileMod_mono (fun z h=>(finitePrime_profile_eq P s b hP hs hb hb1 z).mp h) r
  · apply le_antisymm
    · exact profileB_mono (fun z h=>(finitePrime_profile_eq P s b hP hs hb hb1 z).mpr h)
    · exact profileB_mono (fun z h=>(finitePrime_profile_eq P s b hP hs hb hb1 z).mp h)

/-- Canonical actual profile is an order embedding of deductive theories
    throughout the admissible domain, without asserting syntactic index
    coordinates independently measure all lower-prime gains. -/
theorem finitePrime_closed_order (P:Finset Nat) (s t:Nat→ℝ) (b c:ℝ)
    (hP:∀ r∈P,Nat.Prime r) (hs:∀ r∈P,0≤s r ∧ s r≤1) (hb:0≤b) (hb1:b≤1)
    (ht:∀ r∈P,0≤t r ∧ t r≤1) (hc:0≤c) (hc1:c≤1) :
    (∀ z,Provable (finitePrimeCut P s b) z→Provable (finitePrimeCut P t c) z) ↔
    (∀ r∈P,profileMod (finitePrimeCut P s b) r≤profileMod (finitePrimeCut P t c) r) ∧
    profileB (finitePrimeCut P s b)≤profileB (finitePrimeCut P t c) := by
  constructor
  · intro H
    exact ⟨fun r _=>profileMod_mono H r,profileB_mono H⟩
  · rintro ⟨Hm,Hb⟩
    apply (finitePrime_order_profile P s b (finitePrimeCut P t c) hP hs hb hb1 (fun z hz=>.axiomOf (Or.inl hz))).mpr
    exact ⟨fun r hr=>(profile_extensive_mod P s b r hr (hs r hr).1 (hs r hr).2).trans (Hm r hr),
      (profile_extensive_B P s b hb hb1).trans Hb⟩

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.profileMod_mono
#print axioms ATGPaperIIIActualMixedCut.profileB_mono
#print axioms ATGPaperIIIActualMixedCut.profileB_le_mod
#print axioms ATGPaperIIIActualMixedCut.finitePrime_order_profile
#print axioms ATGPaperIIIActualMixedCut.finitePrime_profile_idempotent
#print axioms ATGPaperIIIActualMixedCut.finitePrime_closed_order
