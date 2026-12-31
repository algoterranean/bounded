import MemoPhysical3566
namespace G3510
open G3446 ATG.BinaryPVProof ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.TwoSorted
noncomputable section
set_option maxHeartbeats 3000000

-- Quiet baseline challenge w=0. For a marked F this is a genuine
-- width-bounded challenge; for an unmarked F all challenges are vacuous.
theorem anchor_reuse_standard (E D F w Z a Z' a':Nat)
    (h:reducedGameActual E D ⟨F,0⟩ Z a)
    (h':reducedGameActual E D ⟨F,w⟩ Z' a'):
    reducedGameActual E D ⟨F,w⟩ Z a:=by
  by_cases hc:realChallenge ⟨F,w⟩
  · have h0:realChallenge ⟨F,0⟩:=⟨hc.1,by simp [Nat.size_zero]⟩
    exact (reduced_reply_cache E D ⟨F,0⟩ ⟨F,w⟩ Z a Z' a' rfl h0 hc h h').1
  · rw [reducedGame_exact] at h ⊢
    exact (game_components _ _ _).mpr ⟨((game_components _ _ _).mp h).1,fun hh=>(hc hh).elim⟩

-- 8 variables reversed: [a', Z', w, a, Z, F, D, E].
def anchorMap3566 : Sub 6 8:=![.var 3,.var 4,z,.var 5,.var 6,.var 7]
def askMap3566 : Sub 6 8:=![.var 0,.var 1,.var 2,.var 5,.var 6,.var 7]
def cacheMap3566 : Sub 6 8:=![.var 3,.var 4,.var 2,.var 5,.var 6,.var 7]
def anchorLaw3566:OpenFormula 8:=
  .imp (.and (openSub anchorMap3566 actualReducedAtom) (openSub askMap3566 actualReducedAtom))
    (openSub cacheMap3566 actualReducedAtom)

theorem anchor_env3566 (P:Structure)(x:Env P 8):
    envSub P x anchorMap3566=sixEnv (x 7) (x 6) (x 5) (value P z x) (x 4) (x 3)∧
    envSub P x askMap3566=sixEnv (x 7) (x 6) (x 5) (x 2) (x 1) (x 0)∧
    envSub P x cacheMap3566=sixEnv (x 7) (x 6) (x 5) (x 2) (x 4) (x 3):=by
  refine ⟨?_,?_,?_⟩ <;> funext j <;> fin_cases j <;> rfl

theorem anchorLaw_true3566 (x:Args 8):standardEval x anchorLaw3566:=by
  rw [←standard_open]
  unfold anchorLaw3566
  simp only [embedOpen,Holds,openSub_exact]
  obtain ⟨ha,hb,hc⟩:=anchor_env3566 standardStructure x
  rw [ha,hb,hc]
  intro h
  have hz:value standardStructure z x=(0:Nat):=rfl
  rw [hz] at h
  exact (standard_open _ _).mpr (anchor_reuse_standard _ _ _ _ _ _ _ _
    ((standard_open _ _).mp h.1) ((standard_open _ _).mp h.2))

theorem anchor_model3566 {P:Structure}(HU:UOpen P)(x:Env P 8)
    (ha:Holds P (sixEnv (x 7) (x 6) (x 5) (value P z x) (x 4) (x 3)) (embedOpen actualReducedAtom))
    (hb:Holds P (sixEnv (x 7) (x 6) (x 5) (x 2) (x 1) (x 0)) (embedOpen actualReducedAtom)):
    Holds P (sixEnv (x 7) (x 6) (x 5) (x 2) (x 4) (x 3)) (embedOpen actualReducedAtom):=by
  have h:=HU anchorLaw3566 anchorLaw_true3566 x
  unfold anchorLaw3566 at h
  simp only [embedOpen,Holds,openSub_exact] at h
  obtain ⟨he,hg,hh⟩:=anchor_env3566 P x
  rw [he,hg,hh] at h
  exact h ⟨ha,hb⟩

-- Same original D, now exactly ∃E,D ∀F ∃Z,a ∀w; reply need not
-- depend on submitted challenge w.  This changes quantifier order,
-- not the SAT statement or physical record.
theorem anchor_quantifier_equiv3566 {P:Structure}(HU:UOpen P):
    Holds P Fin.elim0 ActualReducedD↔
    (∃E D:P.Carrier,∀F:P.Carrier,∃Z a:P.Carrier,∀w:P.Carrier,
      Holds P (sixEnv E D F w Z a) (embedOpen actualReducedAtom)):=by
  change (∃E D:P.Carrier,∀F w:P.Carrier,∃Z a:P.Carrier,
    Holds P (sixEnv E D F w Z a) (embedOpen actualReducedAtom))↔_
  constructor
  · rintro ⟨E,D,h⟩
    refine ⟨E,D,?_⟩
    intro F
    let zeroP:=value P (z:Term 8) (fun _=>F)
    obtain ⟨Z,a,ha⟩:=h F zeroP
    refine ⟨Z,a,?_⟩
    intro w
    obtain ⟨Z',a',hb⟩:=h F w
    let x:Env P 8:=![a',Z',w,a,Z,F,D,E]
    have hzero:value P (z:Term 8) x=zeroP:=by
      change P.func (.zero : Code 0) _ = P.func (.zero : Code 0) _
      congr 1
      funext j
      exact Fin.elim0 j
    apply anchor_model3566 HU x
    · change Holds P (sixEnv E D F (value P z x) Z a) (embedOpen actualReducedAtom)
      rw [hzero];exact ha
    · exact hb
  · rintro ⟨E,D,h⟩
    refine ⟨E,D,?_⟩
    intro F w
    obtain ⟨Z,a,ha⟩:=h F
    exact ⟨Z,a,ha w⟩

#print axioms anchor_reuse_standard
#print axioms anchor_env3566
#print axioms anchorLaw_true3566
#print axioms anchor_model3566
#print axioms anchor_quantifier_equiv3566
end
end G3510
