import GuardedPureChain

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.CanonicalStrings ATG.CoordinateResourcePrograms
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace
open ATGPaperIIIModSyntax ATGPaperIIIModTheory ATG.GuardedRationalScales
noncomputable section

theorem pure_guarded_separation_full (q : Nat) [Fact q.Prime]
    {a d : Nat} (ha : 0<a) (hd : 0<d) (hadlt : a<d) :
    ¬Provable (PureScaleTheory a d) (guardedModGrant 1 1 q) := by
  let b := a+d
  let e := 2*d
  have he : 0<e := by dsimp [e]; omega
  have hab : a*e<b*d := by
    dsimp [b,e]
    have hh := Nat.mul_lt_mul_of_pos_right hadlt hd
    nlinarith
  have hb : b<e := by dsimp [b,e]; omega
  let A₀:=3*a*e
  let A:=2*a*e+b*d
  let B:=a*e+2*b*d
  let L:=3*d*e
  obtain ⟨hA₀,hA₀A,hAB,hBL,hscale,hBR⟩:=triple_ratio_scales ha hd he hab hb
  have hL : 0<L := by omega
  have had : a≤d := by
    have hm := Nat.mul_lt_mul_of_pos_right hb hd
    by_contra! hbad
    have h := Nat.mul_le_mul_right e (Nat.le_of_lt hbad)
    have h' : d*e≤a*e := by simpa [Nat.mul_comm] using h
    have hm' : b*d<d*e := by simpa [Nat.mul_comm] using hm
    omega
  obtain ⟨_,hguard,X,hX,_,hfail⟩:=concrete_pure_rational_guarded_seed q 2 ha hd he hab hb
  let G : GuardedSeed := ⟨2,fun i=>2^((i+1)^L),hostCap A L,X,hX,false⟩
  have hcap : AffineCapAdequate G a d 24 :=
    rational_affine_cap G a d A₀ A L 24 hd had hscale hA₀A hL (fun _=>rfl) rfl
  have hmodel : Satisfies (hull G) (PureScaleTheory a d) := by
    intro f hf n s
    rcases hf with h|⟨m,hm,rfl⟩
    · exact actual_satisfies_V0 G f h n s
    · exact actual_guardedModGrant G a d m hm hcap n s
  apply countermodel_nonproof _ hmodel (targetEnv G B L q) (fun _=>inputStr G)
  have hfull : ∀ᶠ i in (U : Filter Nat),Guard 1 1 (2^((i+1)^B)+q) (2^((i+1)^L)) :=
    hguard.mono fun i hi=>full_guard hi.1
  apply actual_omit_guardedModGrant G 1 1 B L q (Fact.out : q.Prime).pos hL (fun _=>rfl) hfull
  intro t ht
  exact hfail t (ht rfl)


theorem pure_base_separation (q : Nat) [Fact q.Prime]
    {b e : Nat} (hb : 0<b) (he : 0<e) (hbe : b≤e) :
    ¬Provable V0.Axiom (guardedModGrant b e q) := by
  intro h
  by_cases hlt : b<e
  · have hd : 0<2*e := by omega
    have hab : b*e < b*(2*e) := by
      have h := Nat.mul_pos hb he
      nlinarith
    exact pure_guarded_separation q hb hd he hab hlt
      (derives_mono (fun f hf=>Or.inl hf) h)
  · have hh : b=e := by omega
    subst b
    -- Equal positive exponents are equivalent only after monotonicity;
    -- use the direct pure countermodel at a proper intermediate rate.
    let a:=1
    let d:=2
    let b:=3
    let e':=4
    obtain ⟨_,hguard,X,hX,_,hfail⟩:=concrete_pure_rational_guarded_seed q 2
      (a:=1) (d:=2) (b:=3) (e:=4) (by decide) (by decide) (by decide) (by decide) (by decide)
    let A:=2*1*4+3*2
    let B:=1*4+2*3*2
    let L:=3*2*4
    let G : GuardedSeed := ⟨2,fun i=>2^((i+1)^L),hostCap A L,X,hX,false⟩
    have hfull : ∀ᶠ i in (U : Filter Nat),Guard e e (2^((i+1)^B)+q) (2^((i+1)^L)) :=
      hguard.mono (fun i hi=>by
        have hbl := (full_guard hi.1).2
        simp only [Nat.pow_one] at hbl
        exact ⟨hi.1,Nat.pow_le_pow_left hbl e⟩)
    exact countermodel_nonproof (hull G) (actual_satisfies_V0 G)
      (targetEnv G B L q) (fun _=>inputStr G)
      (actual_omit_guardedModGrant G e e B L q (Fact.out : q.Prime).pos (by decide)
        (fun _=>rfl) hfull (fun t ht=>hfail t (ht rfl))) h

#print axioms pure_guarded_separation_full
#print axioms pure_base_separation
end
end ATG.GuardedResourcePrograms
