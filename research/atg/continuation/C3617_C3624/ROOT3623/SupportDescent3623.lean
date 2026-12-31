import PacketLift3623
namespace ROOT3623
open MvPolynomial ROOT3615
variable {σ F K : Type*} [Field F] [Field K] [Algebra F K]

def Allowed {R : Type*} [Field R] (S : Set (σ →₀ ℕ)) (p : MvPolynomial σ R) : Prop :=
  ∀ m ∈ p.support, m ∈ S

/-- PC/PCR where every explicit proof line uses only the indicated pool
of distinct monomials. This does not impose a proof-tree-size bound. -/
inductive PCSupport {R : Type*} [Field R]
    (A : Set (MvPolynomial σ R)) (S : Set (σ →₀ ℕ)) : MvPolynomial σ R → Prop
  | ax p : p ∈ A → Allowed S p → PCSupport A S p
  | lin p q (a b : R) : PCSupport A S p → PCSupport A S q →
      Allowed S (C a * p + C b * q) → PCSupport A S (C a * p + C b * q)
  | var p (x : σ) : PCSupport A S p →
      Allowed S (X x * p) → PCSupport A S (X x * p)

theorem allowed_proj (S : Set (σ →₀ ℕ)) (l : K →ₗ[F] F)
    (p : MvPolynomial σ K) (h : Allowed S p) : Allowed S (proj l p) :=
  fun m hm => h m (proj_support l p hm)

theorem restricted_project (A : Set (MvPolynomial σ F)) (S : Set (σ →₀ ℕ))
    (p : MvPolynomial σ K)
    (h : PCSupport (MvPolynomial.map (algebraMap F K) '' A) S p) :
    ∀ l : K →ₗ[F] F, PCSupport A S (proj l p) := by
  induction h with
  | ax p hp hs =>
    intro l
    obtain ⟨q,hq,rfl⟩ := hp
    have hqs : Allowed S q := by
      intro m hm
      apply hs m
      rw [support_map_of_injective q (algebraMap F K).injective]
      exact hm
    have hpj := allowed_proj S l _ hs
    rw [proj_base] at hpj ⊢
    have hq' := PCSupport.ax q hq hqs
    simpa using PCSupport.lin q q (l 1) 0 hq' hq' (by simpa using hpj)
  | lin p q a b hp hq hs ihp ihq =>
    intro l
    have ht := allowed_proj S l _ hs
    rw [proj_add,proj_scale,proj_scale] at ht ⊢
    have ha := ihp (l.comp (LinearMap.mulLeft F a))
    have hb := ihq (l.comp (LinearMap.mulLeft F b))
    simpa using PCSupport.lin _ _ (1 : F) (1 : F) ha hb (by simpa using ht)
  | var p x hp hs ih =>
    intro l
    have ht := allowed_proj S l _ hs
    rw [proj_X] at ht ⊢
    exact PCSupport.var _ x (ih l) ht

/-- No new distinct monomial anywhere, not just on the final certificate. -/
theorem no_new_distinct_monomials (A : Set (MvPolynomial σ F)) (S : Set (σ →₀ ℕ))
    (h : PCSupport (MvPolynomial.map (algebraMap F K) '' A) S 1) :
    PCSupport A S 1 := by
  obtain ⟨l,hl⟩ := normalized_functional (F := F) (K := K)
  simpa [proj_one l hl] using restricted_project A S 1 h l

#print axioms allowed_proj
#print axioms restricted_project
#print axioms no_new_distinct_monomials
end ROOT3623
