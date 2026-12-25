import PaperIIICantorBooleanOracleBase

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms ATGPaperIIIActualMixedCut
open scoped Computability
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- Explicit numeric code for a single probe with power index zero. -/
def atomCode (b:Bool) (r:FractionCode) : Nat :=
  Nat.pair (if b then 1 else 0) (Nat.pair 0 (Nat.pair r.1 r.2))
def isoBooleanCode (n:Nat) : Nat :=
  let r:=indexBox n
  Nat.pair 5 (Nat.pair (atomCode false r.1)
    (Nat.pair 5 (Nat.pair (atomCode true r.2) (Nat.pair 3 0))))

theorem atomCode_prim (b:Bool) : Primrec (atomCode b) :=
  Primrec₂.natPair.comp (Primrec.const _) (Primrec₂.natPair.comp (Primrec.const 0)
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd))

theorem isoBooleanCode_prim : Primrec isoBooleanCode := by
  have hx:Primrec (fun n=>atomCode false (indexBox n).1):=(atomCode_prim false).comp (Primrec.fst.comp indexBox_prim)
  have hy:Primrec (fun n=>atomCode true (indexBox n).2):=(atomCode_prim true).comp (Primrec.snd.comp indexBox_prim)
  exact Primrec₂.natPair.comp (Primrec.const 5)
    (Primrec₂.natPair.comp hx (Primrec₂.natPair.comp (Primrec.const 5)
      (Primrec₂.natPair.comp hy (Primrec.const _))))

theorem indexBox_proper (n:Nat) : properBox (indexBox n) := by
  have h:=indexRat_valid n
  unfold properBox indexBox
  dsimp
  omega

theorem atomCode_exact (b:Bool) (a d:Nat) (ha:0<a) (hd:a<d) :
    decodeBoolean (atomCode b (a,d))=.atom (b,⟨0,a,d,ha,hd⟩) := by
  cases b <;> rw [atomCode,decodeBoolean] <;> simp [Nat.unpair_pair,rawAtom,ha,hd]

theorem isoBoolean_formula (p q:Nat) (n:Nat) :
    (decodeBoolean (isoBooleanCode n)).formula p q=boxFormula p q (indexBox n) := by
  have hr:=indexBox_proper n
  have ha:0<(indexBox n).1.1:=hr.1
  have hd:(indexBox n).1.1<(indexBox n).1.2:=hr.2.1
  have hb:0<(indexBox n).2.1:=hr.2.2.1
  have he:(indexBox n).2.1<(indexBox n).2.2:=hr.2.2.2
  have hor (x y:Nat) : decodeBoolean (Nat.pair 5 (Nat.pair x y))=.disj (decodeBoolean x) (decodeBoolean y) := by
    rw [decodeBoolean]
    simp [Nat.unpair_pair]
  have hf : decodeBoolean (Nat.pair 3 0)=.falsum := by
    rw [decodeBoolean]
    simp [Nat.unpair_pair]
  rw [isoBooleanCode,hor,hor,hf]
  have h₁:=atomCode_exact false _ _ ha hd
  have h₂:=atomCode_exact true _ _ hb he
  rw [show atomCode false (indexBox n).1=atomCode false ((indexBox n).1.1,(indexBox n).1.2) from rfl,
    show atomCode true (indexBox n).2=atomCode true ((indexBox n).2.1,(indexBox n).2.2) from rfl,h₁,h₂]
  simp [BooleanProbeExpr.formula,boxFormula,hd,he,sideGrant,Probe.sentence,firstBoxGrant,ATG.PaperIIICatalan.disjunction]

theorem isoBoolean_theorem_iff (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) (n:Nat) : isoBooleanCode n∈nativeBooleanTheorems p q S ↔ n∉S := by
  change cantorFiberTheory p q S ((decodeBoolean (isoBooleanCode n)).formula p q) ↔ _
  rw [isoBoolean_formula]
  exact cantorFiber_index_theorem_iff p q hpq S n

theorem nativeBoolean_turing_lower (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) : setOracle S ≤ᵀ nativeBooleanOracle p q S := by
  classical
  let g := nativeBooleanOracle p q S
  have hq : (fun n=>g (isoBooleanCode n)) ≤ᵀ g := primitive_oracle_comp isoBooleanCode_prim
  have hb : (fun n=>Part.some (1-n)) ≤ᵀ g :=
    (Partrec.nat_iff.mp ((Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).to_comp.partrec)).turingReducible
  have hc:=RecursiveIn.comp hb hq
  have he:(fun n=>(g (isoBooleanCode n)).bind (fun x=>Part.some (1-x)))=setOracle S := by
    funext n
    have h:=isoBoolean_theorem_iff p q hpq S n
    by_cases hn:n∈S
    · have hnot:isoBooleanCode n∉nativeBooleanTheorems p q S:=fun h'=>h.mp h' hn
      change (Part.some (if isoBooleanCode n∈nativeBooleanTheorems p q S then 1 else 0)).bind _ = _
      simp [setOracle,hn,hnot,Part.bind_some]
    · have hy:isoBooleanCode n∈nativeBooleanTheorems p q S:=h.mpr hn
      change (Part.some (if isoBooleanCode n∈nativeBooleanTheorems p q S then 1 else 0)).bind _ = _
      simp [setOracle,hn,hy,Part.bind_some]
  exact he ▸ hc

#print axioms atomCode_prim
#print axioms isoBooleanCode_prim
#print axioms indexBox_proper
#print axioms atomCode_exact
#print axioms isoBoolean_formula
#print axioms isoBoolean_theorem_iff
#print axioms nativeBoolean_turing_lower
end
end ATG.GuardedResourcePrograms
