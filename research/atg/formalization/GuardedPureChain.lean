import GuardedPureModModel

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.CanonicalStrings ATG.CoordinateResourcePrograms
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace
open ATGPaperIIIModSyntax ATGPaperIIIModTheory ATG.GuardedRationalScales
noncomputable section

theorem guard_host_mono {a d r x y : Nat} (h : Guard a d r x) (hxy : x≤y) :
    Guard a d r y := by
  refine ⟨h.1.trans hxy,h.2.trans (Nat.pow_le_pow_left ?_ _)⟩
  by_cases hx : x=0
  · simp [hx,bitlen]
  · have hy : 0<y := (Nat.pos_of_ne_zero hx).trans_le hxy
    exact bitlen_le_of_lt_pow (hxy.trans_lt (bitlen_bracket hy).1)

def targetNames (B L q : Nat) : Nat→GProgram
  | 0=> targetTerm B L q
  | 1=> .base
  | 2=> bitlenTerm (targetTerm B L q)
  | 3=> bitlenTerm .base
  | _=> .zero

theorem targetNames_pure (B L q j : Nat) : Pure (targetNames B L q j) := by
  match j with
  | 0=>exact targetTerm_pure B L q
  | 1=>trivial
  | 2=>exact bitlenTerm_pure _ (targetTerm_pure B L q)
  | 3=>exact bitlenTerm_pure _ trivial
  | j+4=>trivial

variable (G : GuardedSeed)

def targetEnv (B L q : Nat) : NEnv (hull G) :=
  fun j=>namedNum G (targetNames B L q j) (fun _=>targetNames_pure B L q j)

/-- A concrete failing guarded grant, in the same literal formula,
    for either a pure or a modular source hull. -/
theorem actual_omit_guardedModGrant (b e B L q : Nat) (hq : 0<q) (hL : 0<L)
    (hhost : ∀ i,G.host i=2^((i+1)^L))
    (hguard : ∀ᶠ i in (U : Filter Nat),Guard b e (2^((i+1)^B)+q) (2^((i+1)^L)))
    (hfail : ∀ t : GProgram, Allowed G t → ∀ᶠ i in (U : Filter Nat),
      ¬ModLocal q (2^((i+1)^B)+q) (trim (G.input i)) (sr G t i)) :
    ¬Holds (hull G) (targetEnv G B L q) (fun _=>inputStr G) (guardedModGrant b e q) := by
  let n := targetEnv G B L q
  let s : SEnv (hull G) := fun _=>inputStr G
  let nr' : NR := fun j=>nr G (targetNames B L q j)
  let sr' : SR := fun _ i=>trim (G.input i)
  have hn : Nrep nr'=(emb G).nImage n := rfl
  have hs : Srep sr'=(emb G).sImage s := rfl
  have hAnte : Eval (hull G) n s (pureGuard cnExp b e) := by
    apply (actual_absolute G _ _ _).mpr
    rw [←hn,←hs,bounded_los]
    apply hguard.mono
    intro i hi
    have hR : nr G (targetTerm B L q) i=2^((i+1)^B)+q := by
      unfold nr execute
      rw [hhost]
      exact targetTerm_at G.m G.cap B L q (i+1) (G.input i) hL (hi.1.trans (by omega))
    have hN1 : nr' 1 i=2^((i+1)^L)+2 := by
      change G.host i+2=_
      rw [hhost]
    have hN0 : nr' 0 i=2^((i+1)^B)+q := hR
    have hN2 : nr' 2 i=bitlen (nr' 0 i) := by
      change getN (run G.m G.cap (G.host i) (G.input i) (bitlenTerm (targetTerm B L q)))=_
      exact bitlenTerm_run _ _ _ _ _
    have hN3 : nr' 3 i=bitlen (nr' 1 i) := by
      change getN (run G.m G.cap (G.host i) (G.input i) (bitlenTerm .base))=_
      exact bitlenTerm_run _ _ _ _ _
    apply (pureGuard_standard_exact b e _ _).mpr
    change 0<nr' 1 i ∧ Guard b e (nr' 0 i) (nr' 1 i) ∧
      nr' 2 i=bitlen (nr' 0 i) ∧ nr' 3 i=bitlen (nr' 1 i)
    refine ⟨by rw [hN1]; exact Nat.zero_lt_succ _,?_,hN2,hN3⟩
    rw [hN0,hN1]
    exact guard_host_mono hi (by omega)
  intro h
  have hmod : Holds (hull G) n s (MOD q) := h hAnte
  obtain ⟨z,hz⟩ := hmod
  let t := sName G z
  have hz' := (actual_absolute G _ _ _).mp hz
  have hzrep : Srep (push (sr G t) sr')=(emb G).sImage (push z s) := by
    funext j
    cases j with
    | zero=>exact sName_den G z
    | succ j=>rfl
  rw [←hn,←hzrep,bounded_los] at hz'
  have hf := hfail t (sName_allowed G z)
  have hc := (hz'.and hguard).mono
    (fun i hi=>by
      have hR : nr' 0 i=2^((i+1)^B)+q := by
        change getN (run G.m G.cap (G.host i) (G.input i) (targetTerm B L q))=_
        rw [hhost]
        exact targetTerm_at _ _ B L q (i+1) (G.input i) hL (hi.2.1.trans (by omega))
      have hm := (matrix_semantics q hq _ _).mp hi.1
      change ModLocal q (nr' 0 i) (trim (G.input i)) (sr G t i) at hm
      rw [hR] at hm
      exact hm)
  exact (Ultrafilter.eventually_not (f:=U)).mp hf hc

/-- Stronger source theory with every fixed positive modulus guarded at
    the smaller scale. It contains each single-prime-power lower-half
    family but no full modular operation. -/
def PureScaleTheory (a d : Nat) (f : FullFormula) : Prop :=
  V0.Axiom f ∨ ∃ m : Nat,0<m ∧ f=guardedModGrant a d m

theorem pure_guarded_separation (q : Nat) [Fact q.Prime]
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    ¬Provable (PureScaleTheory a d) (guardedModGrant b e q) := by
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
  apply actual_omit_guardedModGrant G b e B L q (Fact.out : q.Prime).pos hL (fun _=>rfl) hguard
  intro t ht
  exact hfail t (ht rfl)

#print axioms guard_host_mono
#print axioms targetNames_pure
#print axioms actual_omit_guardedModGrant
#print axioms pure_guarded_separation
end
end ATG.GuardedResourcePrograms
