import StandardV0

/-! Literal Cook--Nguyen MCVP axiom (author draft Def.8.43,
Eq.(8.15), Thm.8.44), using their exact polynomial pairing. -/
namespace ATG.MonotoneTV0
open ATG.TwoSorted FullFormula
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.StandardV0
open ATG.BoundedCanonicalTransfer

noncomputable section

def pairN (a b : Nat) : Nat := (a+b)*(a+b+1)+2*b

def pairT (a b : NTerm) : NTerm :=
  .add (.mul (.add a b) (.add (.add a b) .one)) (.add b b)

theorem pair_monotone {a b c d : Nat} (ha : a≤c) (hb : b≤d) :
    pairN a b ≤ pairN c d := by
  unfold pairN
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add ha hb) (by omega)) (Nat.mul_le_mul_left _ hb)

theorem pair_band (a b : Nat) : pairN a b < (a+b+1)*(a+b+2) := by
  let t := a+b
  change t*(t+1)+2*b < (t+1)*(t+2)
  have h : 2*b ≤ 2*t := Nat.mul_le_mul_left _ (by dsimp [t]; omega)
  have he : (t+1)*(t+2) = t*(t+1)+(t+1)+(t+1) := by
    calc
      (t+1)*(t+2) = (t+1)*(t+1)+(t+1) := Nat.mul_succ _ _
      _ = t*(t+1)+(t+1)+(t+1) := by rw [Nat.succ_mul t (t+1)]
  rw [he]
  omega

theorem pair_injective {a b c d : Nat} (h : pairN a b = pairN c d) :
    a=c ∧ b=d := by
  have hs : a+b = c+d := by
    apply Nat.le_antisymm
    · by_contra hn
      have hm : c+d+1 ≤ a+b := by omega
      have hl := pair_band c d
      have hu : (c+d+1)*(c+d+2) ≤ (a+b)*(a+b+1) :=
        Nat.mul_le_mul hm (by omega)
      have hv : (a+b)*(a+b+1) ≤ pairN a b := by unfold pairN; omega
      omega
    · by_contra hn
      have hm : a+b+1 ≤ c+d := by omega
      have hl := pair_band a b
      have hu : (a+b+1)*(a+b+2) ≤ (c+d)*(c+d+1) :=
        Nat.mul_le_mul hm (by omega)
      have hv : (c+d)*(c+d+1) ≤ pairN c d := by unfold pairN; omega
      omega
  unfold pairN at h
  rw [hs] at h
  omega

def gateValue (g : Nat) (E G I : List Bool) : Nat → Nat → Prop
  | 0,x => rawBit x I
  | z+1,x =>
    (rawBit (pairN (z+1) x) G ∧ ∀ u<g, rawBit (pairN (pairN z u) x) E → gateValue g E G I z u) ∨
    (¬rawBit (pairN (z+1) x) G ∧ ∃ u<g, rawBit (pairN (pairN z u) x) E ∧ gateValue g E G I z u)

def table (g d : Nat) (E G I : List Bool) : List Bool := by
  classical
  exact List.ofFn (fun j : Fin (pairN d g+1) =>
    if ∃ z≤d, ∃ x<g, j.val = pairN z x ∧ gateValue g E G I z x then true else false)

theorem table_length (g d : Nat) (E G I : List Bool) :
    (trim (table g d E G I)).length ≤ pairN d g+1 := by
  apply (trim_length _).trans
  simp [table]

theorem table_value (g d : Nat) (E G I : List Bool) (z x : Nat) (hz : z≤d) (hx : x<g) :
    rawBit (pairN z x) (trim (table g d E G I)) ↔ gateValue g E G I z x := by
  classical
  rw [trim_bit]
  have hlen : pairN z x < pairN d g+1 := by
    have h := pair_monotone hz (Nat.le_of_lt hx)
    omega
  unfold rawBit table
  rw [List.getElem?_ofFn]
  simp [hlen]
  constructor
  · rintro ⟨z',hz',x',hx',he,hv⟩
    obtain ⟨rfl,rfl⟩ := pair_injective he
    exact hv
  · intro h; exact ⟨z,hz,x,hx,rfl,h⟩

/-- Free number slots g=0,d=1; string slots Y=0,E=1,G=2,I=3.
Literal d=0 vacuity of the displayed CN matrix is preserved. -/
def mcvpMatrix : Formula :=
  .allLE (.var 0) (.implies (V0.lt (.var 0) (.var 1))
    (.allLE (.var 2) (.implies (V0.lt (.var 0) (.var 3))
      (.and
        (V0.iffB (.bit (pairT .zero (.var 1)) 0) (.bit (.var 1) 3))
        (V0.iffB (.bit (pairT (.add (.var 0) .one) (.var 1)) 0)
          (.or
            (.and (.bit (pairT (.add (.var 0) .one) (.var 1)) 2)
              (.allLE (.var 2) (.implies (V0.lt (.var 0) (.var 3))
                (.implies (.bit (pairT (pairT (.var 1) (.var 0)) (.var 2)) 1)
                  (.bit (pairT (.var 1) (.var 0)) 0)))))
            (.and (.not (.bit (pairT (.add (.var 0) .one) (.var 1)) 2))
              (.someLE (.var 2) (.and (V0.lt (.var 0) (.var 3))
                (.and (.bit (pairT (pairT (.var 1) (.var 0)) (.var 2)) 1)
                  (.bit (pairT (.var 1) (.var 0)) 0)))))))))))

def bound : NTerm := .add (pairT (.var 1) (.var 0)) .one

theorem eval_pair (n : NEnv stdModel) (s : SEnv stdModel) (a b : NTerm) :
    evalTerm stdModel n s (pairT a b) = pairN (evalTerm stdModel n s a) (evalTerm stdModel n s b) := by
  simp [pairT,pairN,evalTerm,stdModel,Nat.mul_comm 2]
  omega

theorem standard_total : StandardWitness mcvpMatrix bound := by
  intro n s hs
  let g : Nat := n 0
  let d : Nat := n 1
  let E := s 0
  let G := s 1
  let I := s 2
  let Y := trim (table g d E G I)
  refine ⟨Y,trim_canon _,?_ ,?_⟩
  · unfold bound
    change Y.length ≤ (show Nat from evalTerm stdModel n s (pairT (.var 1) (.var 0))) + 1
    rw [eval_pair]
    exact table_length g d E G I
  · simp only [mcvpMatrix,V0.lt,V0.iffB,Eval]
    simp only [eval_pair]
    simp only [evalTerm,stdModel,push]
    intro x hx hx' z hz hz'
    have hxx : x<g := Nat.lt_iff_le_and_ne.mpr hx'
    have hzz : z<d := Nat.lt_iff_le_and_ne.mpr hz'
    have hz1 : z+1≤d := Nat.succ_le_of_lt hzz
    have h0 := table_value g d E G I 0 x (Nat.zero_le _) hxx
    have hn := table_value g d E G I (z+1) x hz1 hxx
    have hv (u : Nat) (hu : u<g) := table_value g d E G I z u (Nat.le_of_lt hzz) hu
    change ((rawBit (pairN 0 x) Y → rawBit x I) ∧ (rawBit x I → rawBit (pairN 0 x) Y)) ∧
      ((rawBit (pairN (z+1) x) Y →
        (rawBit (pairN (z+1) x) G ∧ ∀ u≤g, (u≤g ∧ u≠g) → rawBit (pairN (pairN z u) x) E → rawBit (pairN z u) Y) ∨
        (¬rawBit (pairN (z+1) x) G ∧ ∃ u≤g, (u≤g ∧ u≠g) ∧ rawBit (pairN (pairN z u) x) E ∧ rawBit (pairN z u) Y)) ∧
      (((rawBit (pairN (z+1) x) G ∧ ∀ u≤g, (u≤g ∧ u≠g) → rawBit (pairN (pairN z u) x) E → rawBit (pairN z u) Y) ∨
        (¬rawBit (pairN (z+1) x) G ∧ ∃ u≤g, (u≤g ∧ u≠g) ∧ rawBit (pairN (pairN z u) x) E ∧ rawBit (pairN z u) Y)) →
        rawBit (pairN (z+1) x) Y))
    refine ⟨⟨h0.mp,h0.mpr⟩, ?_,?_⟩
    · intro h
      rcases hn.mp h with ha | ho
      · exact Or.inl ⟨ha.1,fun u _ hu he => (hv u (Nat.lt_iff_le_and_ne.mpr hu)).mpr
          (ha.2 u (Nat.lt_iff_le_and_ne.mpr hu) he)⟩
      · obtain ⟨u,hu,he,hv'⟩ := ho.2
        exact Or.inr ⟨ho.1,u,Nat.le_of_lt hu,Nat.lt_iff_le_and_ne.mp hu,he,(hv u hu).mpr hv'⟩
    · intro h
      apply hn.mpr
      rcases h with ha | ho
      · exact Or.inl ⟨ha.1,fun u hu he => (hv u hu).mp
          (ha.2 u (Nat.le_of_lt hu) (Nat.lt_iff_le_and_ne.mp hu) he)⟩
      · obtain ⟨u,_,hu,he,hv'⟩ := ho.2
        exact Or.inr ⟨ho.1,u,Nat.lt_iff_le_and_ne.mpr hu,he,(hv u (Nat.lt_iff_le_and_ne.mpr hu)).mp hv'⟩



/-- Exact CN axiom, with its free parameters universally understood by
the checked theory semantics. The extra string binder is the output Y. -/
def MCVP : FullFormula := .someS (.bounded mcvpMatrix)

def TV0Axiom (p : FullFormula) : Prop := V0.Axiom p ∨ p = MCVP

theorem cut_total : CutWitness mcvpMatrix bound :=
  bounded_witness_transfer _ _ standard_total

theorem cut_mcvp (n : NEnv canonicalCut) (s : SEnv canonicalCut) :
    Holds canonicalCut n s MCVP := by
  obtain ⟨t,_,h⟩ := cut_total n s
  exact ⟨t,h⟩

theorem std_mcvp (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s MCVP := by
  obtain ⟨t,hc,_,h⟩ := standard_total (stdInclusion.nImage n) (stdInclusion.sImage s)
    (fun j => (s j).property)
  let X : stdCanonical.Str := ⟨t,hc⟩
  refine ⟨X,?_⟩
  apply (std_absoluteness mcvpMatrix n (push X s)).mpr
  have he : stdInclusion.sImage (push X s) = push t (stdInclusion.sImage s) := by
    funext j
    cases j <;> rfl
  rwa [he]

theorem cut_satisfies_TV0 : Satisfies canonicalCut TV0Axiom := by
  intro p hp n s
  rcases hp with h | rfl
  · exact canonicalCut_satisfies_V0 p h n s
  · exact cut_mcvp n s

theorem std_satisfies_TV0 : Satisfies stdCanonical TV0Axiom := by
  intro p hp n s
  rcases hp with h | rfl
  · exact std_satisfies_V0 p h n s
  · exact std_mcvp n s

theorem PowerSentence_TV0_independent :
    ¬ Provable TV0Axiom ATG.PowerCut.PowerSentence ∧
      ¬ Provable TV0Axiom (.not ATG.PowerCut.PowerSentence) := by
  constructor
  · let raw := ofStrings (fun _ => [])
    have hc : CanonS raw := (canonS_rep _).mpr (Filter.Eventually.of_forall fun _ => Or.inl rfl)
    have hp : ATG.NonstandardArithmetic.Poly (Len raw) := ATG.NonstandardArithmetic.std_poly 0
    let s : SEnv canonicalCut := fun _ => ⟨raw,hc,hp⟩
    exact countermodel_nonproof canonicalCut cut_satisfies_TV0 (fun _ => ATG.PowerCut.B) s
      (ATG.PowerCut.cut_power_false s)
  · let n : NEnv stdCanonical := fun _ => stdCanonical.zero
    let s : SEnv stdCanonical := fun _ => ⟨[],Or.inl rfl⟩
    exact countermodel_nonproof stdCanonical std_satisfies_TV0 n s
      (fun hn => hn (canonical_standard_power_sentence n s))

#print axioms standard_total
#print axioms cut_total
#print axioms cut_mcvp
#print axioms std_mcvp
#print axioms cut_satisfies_TV0
#print axioms std_satisfies_TV0
#print axioms PowerSentence_TV0_independent
#print axioms pair_injective
#print axioms table_value
end
end ATG.MonotoneTV0
