import WideProof3121
namespace SourceFrontier3129
open ATG.PaperII LocalProof3113 WideProof3121

/-- Actual retained raw body: each exposed sign is a real separate clause,
    and the last common literal ensures every such body has a witness. -/
def bodyFrom (m i:Nat) : List Bool → CNF
  | [] => []
  | b::bs => [⟨i,b⟩,⟨m-1,true⟩] :: bodyFrom m (i+1) bs

def key (m:Nat)(bs:List Bool) : Word :=
  encodeCNF (retained m (bodyFrom m 0 bs))

theorem bodyFrom_injective (m i:Nat)(a b:List Bool)
    (he:bodyFrom m i a=bodyFrom m i b) : a=b := by
  induction a generalizing i b with
  | nil => cases b <;> simp [bodyFrom] at he ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp [bodyFrom] at he
    | cons y ys =>
      simp only [bodyFrom,List.cons.injEq] at he
      obtain ⟨⟨h,_⟩,ht⟩ := he
      have hxy:=congrArg Literal.positive h
      simp only at hxy
      rw [hxy, ih _ _ ht]

theorem key_injective (m:Nat)(a b:List Bool)(he:key m a=key m b) : a=b := by
  have h := RawParser.formula_encoding_injective he
  unfold key at he
  change retained m (bodyFrom m 0 a)=retained m (bodyFrom m 0 b) at h
  unfold retained at h
  apply bodyFrom_injective m 0
  exact List.append_cancel_left h

/-- A certificate of exact projection factorization suffices even if
    the actual gate padding is different on the two executions. -/
theorem key_factor (m:Nat)(C:α→List Bool)(K:α→Word)
    (h:∀ x,K x=key m (C x))(x y:α)(he:C x=C y) : K x=K y := by
  rw [h x,h y,he]

/-- If the actual retained key exposes all active bits, the equality
    fiber of the zero assignment is singleton (no preserving nonzero update). -/
theorem full_key_injective (m:Nat)(K:List Bool→Word)
    (hf:∀ x,K x=key m x)(a b:List Bool)(he:K a=K b) : a=b := by
  rw [hf a,hf b] at he
  exact key_injective m a b he

/-- Gate-lift exact local simplifications. Truth values of the affine forms
    may come from arbitrary prior auxiliaries, not only input bits. -/
theorem and_simplify (a b:Bool) :
    (false && a)=false ∧ (true && a)=a ∧ (a && a)=a ∧
    (a && !a)=false ∧ (a && b)= (b && a) := by
  cases a <;> cases b <;> decide

/-- Circuit-lift equations are functional in each newly introduced
    auxiliary. This supports rank constraints on the actual lifted output. -/
theorem aux_unique {a b u v:Bool}(hu:u=(a&&b))(hv:v=(a&&b)) : u=v := by
  rw [hu,hv]

/-- Exact affine form eval: append a unique actual nonlinear gate output
    to the valuation and refer to the new coordinate. -/
def Affine (xs:List Bool)(tags:List Bool)(c:Bool) : Bool :=
  (xs.zip tags).foldl (fun v p=>Bool.xor v (p.1 && p.2)) c

theorem affine_tail (xs tags:List Bool)(hlen:xs.length=tags.length)
    (u a c:Bool) :
    Affine (xs++[u]) (tags++[a]) c=Bool.xor (Affine xs tags c) (u&&a) := by
  simp [Affine,List.zip_append,hlen,List.foldl_append]

/-- Equality of actual source-projected output factor on an invariant
    prefix; prior physical packets may differ, but all cited sign projections
    are equal and current output circuit sees only them. -/
theorem source_sign_factor (S:α→σ→β)(p:γ→σ)(K:α→γ→β)
    (h:∀ x z,K x z=S x (p z)) {x y:α}{z w:γ}
    (he:x=y)(hp:p z=p w) : K x z=K y w := by
  rw [h,h,he,hp]

/-- Literal R3065 mismatch implication: a certified teacher cannot pass
    all honest rows under matching actual source outputs. -/
theorem mismatch_contradiction (q matchQuery:Nat→Prop)(r:Nat)
    (proofCert:(∀ i<r,q i)→∃ i<r,¬matchQuery i)
    (actualPass:∀ i<r,q i)(actualMatch:∀ i<r,matchQuery i) : False := by
  obtain ⟨i,hi,hbad⟩:=proofCert actualPass
  exact hbad (actualMatch i hi)

#print axioms bodyFrom_injective
#print axioms key_injective
#print axioms key_factor
#print axioms full_key_injective
#print axioms and_simplify
#print axioms aux_unique
#print axioms affine_tail
#print axioms source_sign_factor
#print axioms mismatch_contradiction
end SourceFrontier3129
