import GuardedPowerBoxSeed
import GuardedVariableProbeCode
import GuardedEffectiveDischarge

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.PaperIIICatalan
noncomputable section

/-- Uniform code of the actual paired box formula, with exponents retained.
An inactive axis contributes no disjunct. -/
theorem powerBoxFormula_code_prim (p q : Nat) :
    Primrec (fun r : PowerBoxCode=>godelFull (powerBoxFormula p q r)) := by
  have hb : Primrec (fun r : PowerBoxCode=>r.1) := Primrec.fst
  have hx := Primrec.fst.comp hb
  have hy := Primrec.snd.comp hb
  have hk : Primrec (fun r : PowerBoxCode=>r.2.1) := Primrec.fst.comp Primrec.snd
  have hl : Primrec (fun r : PowerBoxCode=>r.2.2) := Primrec.snd.comp Primrec.snd
  have hm₁ := natPow_prim.comp (Primrec.const p) (Primrec.succ.comp hk)
  have hm₂ := natPow_prim.comp (Primrec.const q) (Primrec.succ.comp hl)
  have hg₁ := variableClosedCode_prim.comp (hx.pair hm₁)
  have hg₂ := variableClosedCode_prim.comp (hy.pair hm₂)
  have hc₁ := Primrec.nat_lt.comp (Primrec.fst.comp hx) (Primrec.snd.comp hx)
  have hc₂ := Primrec.nat_lt.comp (Primrec.fst.comp hy) (Primrec.snd.comp hy)
  let htail := Primrec.ite hc₂ ((tag2_prim 4).comp hg₂ (Primrec.const (godelFull .falsum))) (Primrec.const (godelFull .falsum))
  apply (Primrec.ite hc₁ ((tag2_prim 4).comp hg₁ htail) htail).of_eq
  intro r
  by_cases h1 : r.1.1.1<r.1.1.2 <;> by_cases h2 : r.1.2.1<r.1.2.2 <;>
    simp [powerBoxFormula,powerBoxList,powerAxisList,disjunction,godelFull,htail,h1,h2,variableClosedCode_exact]

/-- First component specifies both prime-power indices, second component
contains the previous positive box-avoidance witness index and time. -/
def powerBoxDecode (j : Nat) : PowerBoxCode :=
  (decodeBoxIndex j.unpair.2.unpair.1,j.unpair.1.unpair)

theorem powerBoxDecode_prim : Primrec powerBoxDecode := by
  exact (decodeBoxIndex_prim.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))).pair
    (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))

def powerBoxAxiomEmit (c : Nat.Partrec.Code) (p q : Nat) (j : Nat) : Option Nat :=
  let r:=powerBoxDecode j
  let y:=j.unpair.2
  if validBoxTest r.1=true ∧ (Nat.Partrec.Code.evaln y.unpair.2 c y.unpair.1).isSome
  then some (godelFull (powerBoxFormula p q r)) else none

theorem powerBoxAxiomEmit_prim (c : Nat.Partrec.Code) (p q : Nat) : Primrec (powerBoxAxiomEmit c p q) := by
  have hy:=Primrec.snd.comp Primrec.unpair
  have hi:=Primrec.fst.comp (Primrec.unpair.comp hy)
  have ht:=Primrec.snd.comp (Primrec.unpair.comp hy)
  have hr:=powerBoxDecode_prim
  have hv : PrimrecPred (fun j : Nat=>validBoxTest (powerBoxDecode j).1=true) :=
    (validBox_prim.comp (Primrec.fst.comp hr)).of_eq (fun _=>by simp [validBoxTest,validBox])
  have he:=Nat.Partrec.Code.primrec_evaln.comp ((ht.pair (Primrec.const c)).pair hi)
  have he' : PrimrecPred (fun j : Nat=>(Nat.Partrec.Code.evaln j.unpair.2.unpair.2 c j.unpair.2.unpair.1).isSome) :=
    Primrec.primrecPred ((Primrec.option_isSome.comp he).of_eq (fun _=>by simp))
  exact Primrec.ite (hv.and he') (Primrec.option_some.comp ((powerBoxFormula_code_prim p q).comp hr)) (Primrec.const none)

theorem powerBoxAxiomEmit_exact (c : Nat.Partrec.Code) (p q : Nat) (A : Set ResourcePoint)
    (hc : ∀ r,validBox r→((∃ k,(Nat.Partrec.Code.evaln k c (encodeBoxIndex r)).isSome)↔boxAvoid A r))
    (z : FullFormula) :
    (∃ j,powerBoxAxiomEmit c p q j=some (godelFull z)) ↔
      ∃ r : PowerBoxCode,validBox r.1 ∧ boxAvoid A r.1 ∧ z=powerBoxFormula p q r := by
  constructor
  · rintro ⟨j,hj⟩
    unfold powerBoxAxiomEmit at hj
    dsimp only at hj
    split at hj
    · rename_i hh
      let r:=powerBoxDecode j
      have hv : validBox r.1 := by simpa [r,validBoxTest,validBox] using hh.1
      have ha := (hc r.1 hv).mp ⟨j.unpair.2.unpair.2,by
        simp only [r,powerBoxDecode,encode_decode_box]; exact hh.2⟩
      exact ⟨r,hv,ha,godelFull_injective (Option.some.inj hj).symm⟩
    · simp at hj
  · rintro ⟨r,hv,ha,rfl⟩
    obtain ⟨k,hk⟩ := (hc r.1 hv).mpr ha
    have ht : validBoxTest r.1=true := by simpa [validBoxTest,validBox] using hv
    exact ⟨Nat.pair (Nat.pair r.2.1 r.2.2) (Nat.pair (encodeBoxIndex r.1) k),by
      simp [powerBoxAxiomEmit,powerBoxDecode,Nat.unpair_pair,decode_encode_box,ht,hk]⟩

def powerBoxBaseEmit (c₀ c : Nat.Partrec.Code) (p q : Nat) (j : Nat) : Option Nat :=
  if j.unpair.1=0 then baseAxiomEmit c₀ j.unpair.2 else powerBoxAxiomEmit c p q j.unpair.2

theorem powerBoxBaseEmit_prim (c₀ c : Nat.Partrec.Code) (p q : Nat) : Primrec (powerBoxBaseEmit c₀ c p q) := by
  have ht := Primrec.fst.comp Primrec.unpair
  have hi := Primrec.snd.comp Primrec.unpair
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) ((baseAxiomEmit_prim c₀).comp hi)
    ((powerBoxAxiomEmit_prim c p q).comp hi)

theorem commonPowerBoxSeed_godelEnumerable (p q : Nat) (A : Set ResourcePoint)
    (h : CEBoxAvoid A) : GodelEnumerable (commonPowerBoxSeed p q A) := by
  obtain ⟨c₀,hc₀⟩:=closedV0_godelEnumerable
  obtain ⟨f,hf,hf'⟩:=h
  obtain ⟨c,hc⟩:=box_machine_code f hf
  have hc' : ∀ r,validBox r→((∃ k,(Nat.Partrec.Code.evaln k c (encodeBoxIndex r)).isSome)↔boxAvoid A r) :=
    fun r hr=>(hc r).trans (hf' r hr)
  have hpart : Partrec (fun j=>(powerBoxBaseEmit c₀ c p q j : Part Nat)) :=
    Computable.ofOption (powerBoxBaseEmit_prim c₀ c p q).to_comp
  obtain ⟨C,hC⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hpart)
  refine ⟨C,?_⟩
  intro z
  simp only [hC,Part.mem_coe,Option.mem_def]
  constructor
  · rintro (hb|hr)
    · obtain ⟨j,hj⟩:=(baseAxiomEmit_exact c₀ z).mpr ((hc₀ z).mp hb)
      exact ⟨Nat.pair 0 j,by simp [powerBoxBaseEmit,Nat.unpair_pair,hj]⟩
    · obtain ⟨j,hj⟩:=(powerBoxAxiomEmit_exact c p q A hc' z).mpr hr
      exact ⟨Nat.pair 1 j,by simp [powerBoxBaseEmit,Nat.unpair_pair,hj]⟩
  · rintro ⟨j,hj⟩
    unfold powerBoxBaseEmit at hj
    split at hj
    · exact Or.inl ((hc₀ z).mpr ((baseAxiomEmit_exact c₀ z).mp ⟨_,hj⟩))
    · exact Or.inr ((powerBoxAxiomEmit_exact c p q A hc' z).mp ⟨_,hj⟩)

/-- Arbitrary nonempty compact proper family with c.e. avoided lower boxes
has the actual syntactic common theory as a c.e. theory. No hComplete. -/
theorem compact_common_godelEnumerable_of_boxes (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A : Set ResourcePoint) (hA : IsCompact A) (hn : A.Nonempty) (hP : ∀ u∈A,properPoint u)
    (h : CEBoxAvoid A) : GodelEnumerable (compactCommon p q A) := by
  rw [←compact_common_powerBox_presentation p q hpq A hA hn hP]
  exact actual_syntactic_enum _ (commonPowerBoxSeed_godelEnumerable p q A h)

/-- Fully unconditional syntactic compact effectivity criterion in the
manuscript's proper rational rectangle. This does not use custom
syntactic-semantic completeness, not even as an explicit premise. -/
theorem compact_effective_lower_exact (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (R : RationalRect) (A : Set ResourcePoint) (hA : IsCompact A) (hn : A.Nonempty)
    (hU : relativeUpper R.region A) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q A) ↔
      CEOpenLowerCover R.region A := by
  constructor
  · exact compact_effective_lower_necessity p q hpq R A hA hn hU
  · intro h
    have hP : ∀ u∈A,properPoint u := fun u hu=>(rationalRect_proper R u (hU.1 hu)).1
    refine ⟨commonPowerBoxSeed p q A,commonPowerBoxSeed_godelEnumerable p q A
      (cover_open_recovers_boxes R A hU h),compact_common_powerBox_presentation p q hpq A hA hn hP⟩

theorem compact_effective_rect_exact (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (R : RationalRect) (A : Set ResourcePoint) (hA : IsCompact A) (hn : A.Nonempty)
    (hU : relativeUpper R.region A) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q A) ↔
      CEOpenRectCover R.region A :=
  (compact_effective_lower_exact p q hpq R A hA hn hU).trans
    ⟨lower_cover_to_rect R A,rect_cover_to_lower R A hU⟩

#print axioms powerBoxFormula_code_prim
#print axioms powerBoxAxiomEmit_exact
#print axioms commonPowerBoxSeed_godelEnumerable
#print axioms compact_common_godelEnumerable_of_boxes
#print axioms compact_effective_lower_exact
#print axioms compact_effective_rect_exact
end
end ATG.GuardedResourcePrograms
