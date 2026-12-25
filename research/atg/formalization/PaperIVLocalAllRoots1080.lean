import PaperIVLocalRootCode1080

/-! Every actual root in every actual monic quotient field admits the
complete literal standard checker certificate with the very same modulus
and same root. No minimal-binomial assumption. Conversely the literal
certificate forces that actual root equation in its supplied quotient. -/
namespace ATG.PaperIVLocal1080
open ATG.PaperIVLocal1079 ATG.FiveBoundedRecord ATG.FivePowerQuotient Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

theorem quotient_rep_degree {f : F5[X]} (hf : f.Monic) (hd : 0<f.natDegree)
    (r : AdjoinRoot f) : (AdjoinRoot.modByMonicHom hf r).natDegree<f.natDegree := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective r
  rw [AdjoinRoot.modByMonicHom_mk]
  by_cases hz : p %ₘ f=0
  · simpa [hz] using hd
  · apply (natDegree_lt_iff_degree_lt hz).mpr
    rw [←degree_eq_natDegree hf.ne_zero]
    exact degree_modByMonic_lt p hf

def rootRows {f : F5[X]} (hf : f.Monic) (n : Nat) (r : AdjoinRoot f) (i : Nat) : F5[X] :=
  if i=n+1 then C 2 else AdjoinRoot.modByMonicHom hf (r^(2^i))

theorem rootRows_degree {f : F5[X]} (hf : f.Monic) (hd : 0<f.natDegree)
    (n : Nat) (r : AdjoinRoot f) (i : Nat) :
    (rootRows hf n r i).natDegree<f.natDegree := by
  unfold rootRows
  split
  · simpa using hd
  · exact quotient_rep_degree hf hd _

theorem rootRows_value {f : F5[X]} (hf : f.Monic) (n : Nat) (r : AdjoinRoot f)
    (hr : r^(2^(n+1))=2) (i : Nat) :
    AdjoinRoot.mk f (rootRows hf n r i)=r^(2^i) := by
  unfold rootRows
  split
  · rename_i he
    rw [he,hr,AdjoinRoot.mk_C,map_ofNat]
  · exact AdjoinRoot.mk_leftInverse hf _

def quotientRows {f : F5[X]} (hf : f.Monic) (n : Nat) (r : AdjoinRoot f) (i : Nat) :
    F5[X] := ((rootRows hf n r i)^2-rootRows hf n r (i+1))/ₘ f

theorem quotientRows_degree {f : F5[X]} (hf : f.Monic) (hd : 0<f.natDegree)
    (n : Nat) (r : AdjoinRoot f) (i : Nat) :
    (quotientRows hf n r i).natDegree<f.natDegree := by
  have h1 := rootRows_degree hf hd n r i
  have h2 := rootRows_degree hf hd n r (i+1)
  have hpow : ((rootRows hf n r i)^2).natDegree ≤ 2*(rootRows hf n r i).natDegree :=
    natDegree_pow_le
  have hsub := natDegree_sub_le ((rootRows hf n r i)^2) (rootRows hf n r (i+1))
  unfold quotientRows
  rw [natDegree_divByMonic _ hf]
  omega

theorem quotientRows_exact {f : F5[X]} (hf : f.Monic) (n : Nat) (r : AdjoinRoot f)
    (hr : r^(2^(n+1))=2) (i : Nat) :
    (rootRows hf n r i)^2=rootRows hf n r (i+1)+quotientRows hf n r i*f := by
  have he : AdjoinRoot.mk f ((rootRows hf n r i)^2)=AdjoinRoot.mk f (rootRows hf n r (i+1)) := by
    rw [map_pow,rootRows_value hf n r hr i,rootRows_value hf n r hr (i+1),←pow_mul,pow_succ]
  have hdiv := AdjoinRoot.mk_eq_mk.mp he
  have hz := (modByMonic_eq_zero_iff_dvd hf).mpr hdiv
  have hh := modByMonic_add_div ((rootRows hf n r i)^2-rootRows hf n r (i+1)) hf
  rw [hz,zero_add] at hh
  unfold quotientRows
  linear_combination -hh

theorem every_root_flat_record {f : F5[X]} (hf : f.Monic) (hd : 0<f.natDegree)
    (n : Nat) (r : AdjoinRoot f) (hr : r^(2^(n+1))=2) :
    ∃ W P, GeoCheck n f.natDegree W P ∧ flatModulus f.natDegree W=f ∧
      ∀ i≤n+1, AdjoinRoot.mk f (flatU f.natDegree W i)=r^(2^i) := by
  let u := rootRows hf n r
  let q := quotientRows hf n r
  let d := f.natDegree
  let W := encode n d (rootData u q f)
  have hut : u (n+1)=C 2 := by simp [u,rootRows]
  have hcheck := root_record_check n d u q f hd hf rfl
    (rootRows_degree hf hd n r) (quotientRows_degree hf hd n r) hut
    (fun i _=>quotientRows_exact hf n r hr i)
  have hdec := root_record_decode n d u q f W rfl hcheck rfl (rootRows_degree hf hd n r)
  refine ⟨W,pointWord n d W,lift_original_check hcheck,hdec.1,?_⟩
  intro i hi
  rw [hdec.2 i hi]
  exact rootRows_value hf n r hr i

/-- Literal standard coefficient record iff the actual quotient root,
with modulus and initial coordinate fixed, not a substituted easier root. -/
theorem every_root_exact_iff {f : F5[X]} (hf : f.Monic) (hd : 0<f.natDegree)
    (n : Nat) (r : AdjoinRoot f) :
    r^(2^(n+1))=2 ↔ ∃ W P, GeoCheck n f.natDegree W P ∧ flatModulus f.natDegree W=f ∧
      AdjoinRoot.mk f (flatU f.natDegree W 0)=r := by
  constructor
  · intro hr
    obtain ⟨W,P,hg,hm,hu⟩ := every_root_flat_record hf hd n r hr
    refine ⟨W,P,hg,hm,?_⟩
    simpa using hu 0 (by omega)
  · rintro ⟨W,P,hg,hm,hu⟩
    let z (i : Nat) := AdjoinRoot.mk f (flatU f.natDegree W i)
    have hs (i : Nat) (hi : i≤n) : z (i+1)=(z i)^2 := by
      have hc := decoded_step (geo_to_original hg) hi
      change (flatU f.natDegree W i)^2=flatU f.natDegree W (i+1)+
        polyOf f.natDegree (qVal W i)*flatModulus f.natDegree W at hc
      rw [hm] at hc
      have he := congrArg (AdjoinRoot.mk f) hc
      change AdjoinRoot.mk f ((flatU f.natDegree W i)^2)=
        AdjoinRoot.mk f (flatU f.natDegree W (i+1)+polyOf f.natDegree (qVal W i)*f) at he
      rw [map_pow,map_add,map_mul,(AdjoinRoot.mk_eq_zero.mpr dvd_rfl),mul_zero,add_zero] at he
      exact he.symm
    have hp (i : Nat) (hi : i≤n+1) : z i=r^(2^i) := by
      induction i with
      | zero=>simpa [z] using hu
      | succ i ih=>rw [hs i (by omega),ih (by omega),←pow_mul,pow_succ]
    have hterm : z (n+1)=2 := by
      unfold z
      rw [decoded_geo_terminal hg,AdjoinRoot.mk_C,map_ofNat]
    exact (hp (n+1) le_rfl).symm.trans hterm

theorem every_genuine_root_field_certificate {f : F5[X]} (hf : f.Monic)
    (hi : Irreducible f) (n : Nat) (r : AdjoinRoot f) :
    r^(2^(n+1))=2 ↔ ∃ W P, GeoCheck n f.natDegree W P ∧ flatModulus f.natDegree W=f ∧
      AdjoinRoot.mk f (flatU f.natDegree W 0)=r ∧
      ∀ Z, ¬ FactorCheck n f.natDegree W Z := by
  constructor
  · intro h
    obtain ⟨W,P,hg,hm,hu⟩ := (every_root_exact_iff hf hi.natDegree_pos n r).mp h
    refine ⟨W,P,hg,hm,hu,?_⟩
    exact (no_factor_iff_irreducible hg).mpr (by simpa [hm] using hi)
  · rintro ⟨W,P,hg,hm,hu,_⟩
    exact (every_root_exact_iff hf hi.natDegree_pos n r).mpr ⟨W,P,hg,hm,hu⟩

#print axioms quotient_rep_degree
#print axioms rootRows_degree
#print axioms rootRows_value
#print axioms quotientRows_degree
#print axioms quotientRows_exact
#print axioms every_root_flat_record
#print axioms every_root_exact_iff
#print axioms every_genuine_root_field_certificate
end
end ATG.PaperIVLocal1080
