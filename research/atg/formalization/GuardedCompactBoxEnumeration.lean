import GuardedCompactBoxConverse

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

def commonBoxSeed (p q : Nat) (A : Set ResourcePoint) : Theory :=
  fun z=>closedSeed V0.Axiom z ∨ ∃ r,validBox r ∧ boxAvoid A r ∧ z=boxFormula p q r

def validBoxTest (r : BoxCode) : Bool :=
  decide (0<r.1.1 ∧ r.1.1≤r.1.2 ∧ 0<r.2.1 ∧ r.2.1≤r.2.2)

theorem validBox_prim : PrimrecPred validBox :=
  (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.fst)).and
    ((Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)).and
      ((Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd)).and
        (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))

def boxAxiomEmit (c : Nat.Partrec.Code) (p q : Nat) (j : Nat) : Option Nat :=
  let r := decodeBoxIndex j.unpair.1
  if validBoxTest r=true ∧ (Nat.Partrec.Code.evaln j.unpair.2 c j.unpair.1).isSome
  then some (godelFull (boxFormula p q r)) else none

theorem boxAxiomEmit_prim (c : Nat.Partrec.Code) (p q : Nat) : Primrec (boxAxiomEmit c p q) := by
  have hi := Primrec.fst.comp Primrec.unpair
  have ht := Primrec.snd.comp Primrec.unpair
  have hr := decodeBoxIndex_prim.comp hi
  have hv : PrimrecPred (fun j : Nat=>validBoxTest (decodeBoxIndex j.unpair.1)=true) :=
    (validBox_prim.comp hr).of_eq (fun _=>by simp [validBoxTest,validBox])
  have he := Nat.Partrec.Code.primrec_evaln.comp ((ht.pair (Primrec.const c)).pair hi)
  have he' : PrimrecPred (fun j : Nat=>(Nat.Partrec.Code.evaln j.unpair.2 c j.unpair.1).isSome) :=
    Primrec.primrecPred ((Primrec.option_isSome.comp he).of_eq (fun _=>by simp))
  exact Primrec.ite (hv.and he') (Primrec.option_some.comp ((boxFormula_code_prim p q).comp hr))
    (Primrec.const none)

theorem encode_decode_box (n : Nat) : encodeBoxIndex (decodeBoxIndex n)=n := by
  simp [encodeBoxIndex,decodeBoxIndex,Nat.pair_unpair]

theorem boxAxiomEmit_exact (c : Nat.Partrec.Code) (p q : Nat) (A : Set ResourcePoint)
    (hc : ∀ r,validBox r→((∃ k,(Nat.Partrec.Code.evaln k c (encodeBoxIndex r)).isSome)↔boxAvoid A r))
    (z : FullFormula) :
    (∃ j,boxAxiomEmit c p q j=some (godelFull z)) ↔
      ∃ r,validBox r ∧ boxAvoid A r ∧ z=boxFormula p q r := by
  constructor
  · rintro ⟨j,hj⟩
    unfold boxAxiomEmit at hj
    dsimp only at hj
    split at hj
    · rename_i hh
      let r := decodeBoxIndex j.unpair.1
      have hv : validBox r := by simpa [r,validBoxTest,validBox] using hh.1
      have ha := (hc r hv).mp ⟨j.unpair.2,by simp only [r,encode_decode_box]; exact hh.2⟩
      exact ⟨r,hv,ha,godelFull_injective (Option.some.inj hj).symm⟩
    · simp at hj
  · rintro ⟨r,hv,ha,rfl⟩
    obtain ⟨k,hk⟩ := (hc r hv).mpr ha
    have ht : validBoxTest r=true := by simpa [validBoxTest,validBox] using hv
    exact ⟨Nat.pair (encodeBoxIndex r) k,by simp [boxAxiomEmit,Nat.unpair_pair,decode_encode_box,ht,hk]⟩

def boxBaseEmit (c₀ c : Nat.Partrec.Code) (p q : Nat) (j : Nat) : Option Nat :=
  if j.unpair.1=0 then baseAxiomEmit c₀ j.unpair.2 else boxAxiomEmit c p q j.unpair.2

theorem boxBaseEmit_prim (c₀ c : Nat.Partrec.Code) (p q : Nat) : Primrec (boxBaseEmit c₀ c p q) := by
  have ht := Primrec.fst.comp Primrec.unpair
  have hi := Primrec.snd.comp Primrec.unpair
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) ((baseAxiomEmit_prim c₀).comp hi)
    ((boxAxiomEmit_prim c p q).comp hi)

/-- An explicit effective axiom list over the genuine literal closed
    V0 base, using only paired prime-probe boxes (or a single probe when
    one threshold is one). This direction requires no completeness. -/
theorem commonBoxSeed_godelEnumerable (p q : Nat) (A : Set ResourcePoint)
    (h : CEBoxAvoid A) : GodelEnumerable (commonBoxSeed p q A) := by
  obtain ⟨c₀,hc₀⟩:=closedV0_godelEnumerable
  obtain ⟨f,hf,hf'⟩:=h
  obtain ⟨c,hc⟩:=box_machine_code f hf
  have hc' : ∀ r,validBox r→((∃ k,(Nat.Partrec.Code.evaln k c (encodeBoxIndex r)).isSome)↔boxAvoid A r) :=
    fun r hr=>(hc r).trans (hf' r hr)
  have hpart : Partrec (fun j=>(boxBaseEmit c₀ c p q j : Part Nat)) :=
    Computable.ofOption (boxBaseEmit_prim c₀ c p q).to_comp
  obtain ⟨C,hC⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hpart)
  refine ⟨C,?_⟩
  intro z
  simp only [hC,Part.mem_coe,Option.mem_def]
  constructor
  · rintro (hb|hr)
    · obtain ⟨j,hj⟩:=(baseAxiomEmit_exact c₀ z).mpr ((hc₀ z).mp hb)
      exact ⟨Nat.pair 0 j,by simp [boxBaseEmit,Nat.unpair_pair,hj]⟩
    · obtain ⟨j,hj⟩:=(boxAxiomEmit_exact c p q A hc' z).mpr hr
      exact ⟨Nat.pair 1 j,by simp [boxBaseEmit,Nat.unpair_pair,hj]⟩
  · rintro ⟨j,hj⟩
    unfold boxBaseEmit at hj
    split at hj
    · exact Or.inl ((hc₀ z).mpr ((baseAxiomEmit_exact c₀ z).mp ⟨_,hj⟩))
    · exact Or.inr ((boxAxiomEmit_exact c p q A hc' z).mp ⟨_,hj⟩)

theorem commonBoxSeed_sound (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A : Set ResourcePoint) (hA : ∀ u∈A,properPoint u) (z : FullFormula)
    (hz : commonBoxSeed p q A z) : compactCommon p q A z := by
  rcases hz with h|⟨r,hr,ha,rfl⟩
  · obtain ⟨w,hw,rfl⟩:=h
    exact fun u hu=>⟨universalClose_closed _,.axiomOf ⟨w,Or.inl hw,rfl⟩⟩
  · exact (compactCommon_box p q hpq A hA r hr).mpr ha

/-- Lower-box negative information on a rational rectangle yields an
    actual, explicitly c.e., sound compact-family prime-probe presentation. -/
theorem open_cover_sound_presentation (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (R : RationalRect) (A : Set ResourcePoint) (hU : relativeUpper R.region A)
    (hA : ∀ u∈A,properPoint u) (h : CEOpenLowerCover R.region A) :
    GodelEnumerable (commonBoxSeed p q A) ∧ ∀ z,commonBoxSeed p q A z→compactCommon p q A z :=
  ⟨commonBoxSeed_godelEnumerable p q A (cover_open_recovers_boxes R A hU h),
    commonBoxSeed_sound p q hpq A hA⟩

#print axioms boxAxiomEmit_prim
#print axioms boxAxiomEmit_exact
#print axioms boxBaseEmit_prim
#print axioms commonBoxSeed_godelEnumerable
#print axioms commonBoxSeed_sound
#print axioms open_cover_sound_presentation
end
end ATG.GuardedResourcePrograms
