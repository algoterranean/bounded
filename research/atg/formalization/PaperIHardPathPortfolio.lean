import PaperIHardGateCompose
import PaperIHardPathUnique

/-! Actual finite path checker after compilation of candidate named words.
If a candidate output is a genuine verifying path-CNF assignment, this
checker accepts; if it accepts, every indicated vertex is the true path.
Consequently coverage by finite advice candidates would compute PMM by
ordinary OR over checked candidates, never by selecting an arbitrary output. -/
namespace PaperI.HardNative
open ATG.GuardedGateCompiler ATG.PaperII ATG.PaperII.RawParser PaperI.Native
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def eitherGate (a b : MG) : MG := .any 2 fun i=>if i.val=0 then a else b

theorem eitherGate_exact (m : Nat) (X : Nat→Nat→Prop) (a b : MG) :
    holds m X (eitherGate a b)↔holds m X a∨holds m X b := by
  simp [eitherGate,holds,Fin.exists_fin_two]

def equalGate (a b : MG) : MG := eitherGate (both a b) (both (.neg a) (.neg b))

theorem equalGate_exact (m : Nat) (X : Nat→Nat→Prop) (a b : MG) :
    holds m X (equalGate a b)↔(holds m X a↔holds m X b) := by
  rw [equalGate,eitherGate_exact,both_holds,both_holds]
  simp only [holds]
  tauto

def pathChecker (L : Layout) (A : Nat→MG) : MG :=
  both (.all L.N fun v=>equalGate (A (pathIndex L 0 v.val)) (.const (decide (v.val=0))))
    (.all L.k fun j=>.all L.N fun u=>.all L.N fun v=>
      eitherGate (.neg (A (pathIndex L j.val u.val)))
        (equalGate (A (pathIndex L (j.val+1) v.val)) (.read 0 (edgeAddr L.N j.val u.val v.val))))

theorem pathChecker_sem (L : Layout) (F : Fits L) (A : Nat→MG) :
    holds 1 (EdgeInput L.N L.next) (pathChecker L A)↔
      (∀ v<L.N,holds 1 (EdgeInput L.N L.next) (A (pathIndex L 0 v))↔v=0) ∧
      (∀ j<L.k,∀ u<L.N,∀ v<L.N,
        holds 1 (EdgeInput L.N L.next) (A (pathIndex L j u))→
        (holds 1 (EdgeInput L.N L.next) (A (pathIndex L (j+1) v))↔L.next j u=v)) := by
  simp only [pathChecker,both_holds,holds,equalGate_exact,eitherGate_exact]
  constructor
  · rintro ⟨h0,hstep⟩
    refine ⟨fun v hv=>by simpa using h0 ⟨v,hv⟩,?_⟩
    intro j hj u hu v hv h
    rcases hstep ⟨j,hj⟩ ⟨u,hu⟩ ⟨v,hv⟩ with hn|he
    · exact (hn h).elim
    · exact he.trans (edgeInput_exact _ _ _ _ F.npos hu hv _)
  · rintro ⟨h0,hs⟩
    refine ⟨fun v=>by simpa using h0 v.val v.isLt,?_⟩
    intro j u v
    by_cases h:holds 1 (EdgeInput L.N L.next) (A (pathIndex L j.val u.val))
    · exact Or.inr ((hs _ j.isLt _ u.isLt _ v.isLt h).trans (edgeInput_exact _ _ _ _ F.npos u.isLt v.isLt _).symm)
    · exact Or.inl h

theorem pathChecker_forces (L : Layout) (F : Fits L) (A : Nat→MG)
    (h : holds 1 (EdgeInput L.N L.next) (pathChecker L A)) :
    ∀ j≤L.k,∀ v<L.N,holds 1 (EdgeInput L.N L.next) (A (pathIndex L j v))↔v=pathVertex L j := by
  have he := (pathChecker_sem L F A).mp h
  intro j hj
  induction j with
  | zero=>exact he.1
  | succ j ih=>
    intro v hv
    let u:=pathVertex L j
    have hu:=pathVertex_bound L F j (by omega)
    have h0:holds 1 (EdgeInput L.N L.next) (A (pathIndex L j u)) := (ih (by omega) u hu).mpr rfl
    rw [he.2 j (by omega) u hu v hv h0]
    simp [u,pathVertex,eq_comm]

theorem pathChecker_accepts_real (L : Layout) (F : Fits L) (A : Nat→MG) (W : Bits)
    (he : ∀ i,holds 1 (EdgeInput L.N L.next) (A i)↔W.getD i false=true)
    (h : verify (encodeCNF (pathCNF L)) W=true) : holds 1 (EdgeInput L.N L.next) (pathChecker L A) := by
  obtain ⟨a,hw,f,hf,hv⟩ := (verify_iff _ _).mp h
  have hf' : f=pathCNF L := formula_encoding_injective hf
  subst f
  have hm : W=mark a := hw.symm
  subst W
  have hb (j v : Nat) (hj:j≤L.k) (hv':v<L.N) :
      holds 1 (EdgeInput L.N L.next) (A (pathIndex L j v))↔v=pathVertex L j := by
    rw [he]
    have hlen : a.length=pathWidth L := by simp [pathCNF_unique L F a hv,pathAssignment]
    have hi : pathIndex L j v<a.length := hlen.symm ▸ pathIndex_bound L j v hj hv'
    simp only [mark,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
    exact pathCNF_forces L F a hv j hj v hv'
  apply (pathChecker_sem L F A).mpr
  refine ⟨fun v hv=>hb 0 v (Nat.zero_le _) hv,?_⟩
  intro j hj u hu v hv' hh
  have h1: u=pathVertex L j := (hb j u hj.le hu).mp hh
  rw [hb (j+1) v (by omega) hv',h1]
  simp [pathVertex,eq_comm]

def endpointPortfolio (L : Layout) {k : Nat} (A : Fin k→Nat→MG) (v : Nat) : MG :=
  .any k fun i=>both (pathChecker L (A i)) (A i (pathIndex L L.k v))

theorem endpointPortfolio_exact (L : Layout) (F : Fits L) {k : Nat} (A : Fin k→Nat→MG)
    (h : ∃ i,holds 1 (EdgeInput L.N L.next) (pathChecker L (A i))) (v : Nat) (hv : v<L.N) :
    holds 1 (EdgeInput L.N L.next) (endpointPortfolio L A v)↔v=pathVertex L L.k := by
  simp only [endpointPortfolio,holds,both_holds]
  constructor
  · rintro ⟨i,hi,hv'⟩
    exact (pathChecker_forces L F (A i) hi _ le_rfl _ hv).mp hv'
  · intro he
    obtain ⟨i,hi⟩:=h
    exact ⟨i,hi,(pathChecker_forces L F (A i) hi _ le_rfl _ hv).mpr he⟩

theorem eitherGate_depth (D : Nat) (a b : MG) (ha : depthBound D a) (hb : depthBound D b) :
    depthBound (D+1) (eitherGate a b) := by
  intro i;dsimp [eitherGate];split <;> assumption

theorem equalGate_depth (D : Nat) (a b : MG) (ha : depthBound D a) (hb : depthBound D b) :
    depthBound (D+3) (equalGate a b) := by
  apply eitherGate_depth (D+2)
  · exact depth_mono _ _ (both_depth ha hb)
  · exact both_depth (show depthBound (D+1) (.neg a) from ha) (show depthBound (D+1) (.neg b) from hb)

theorem pathChecker_depth (L : Layout) (A : Nat→MG) (D : Nat) (hA : ∀ i,depthBound D (A i)) :
    depthBound (D+8) (pathChecker L A) := by
  unfold pathChecker
  apply both_depth
  · intro v
    apply depth_le (by omega : D+3≤D+6)
    exact equalGate_depth _ _ _ (hA _) (by cases D <;> trivial)
  · intro j u v
    apply eitherGate_depth (D+3)
    · exact depth_le (by omega : D+1≤D+3) _ (show depthBound (D+1) (.neg (A (pathIndex L j.val u.val))) from hA _)
    · exact equalGate_depth _ _ _ (hA _) (by cases D <;> trivial)

theorem eitherGate_fan (B : Nat) (a b : MG) (hB : 2≤B) (ha : fanBound B a) (hb : fanBound B b) :
    fanBound B (eitherGate a b) := by
  refine ⟨hB,fun i=>?_⟩;dsimp [eitherGate];split <;> assumption

theorem equalGate_fan (B : Nat) (a b : MG) (hB : 2≤B) (ha : fanBound B a) (hb : fanBound B b) :
    fanBound B (equalGate a b) := by
  apply eitherGate_fan _ _ _ hB
  · exact both_fan hB ha hb
  · exact both_fan hB ⟨by omega,ha⟩ ⟨by omega,hb⟩

theorem pathChecker_fan (L : Layout) (A : Nat→MG) (B : Nat) (hB : 2≤B) (hN : L.N≤B) (hk : L.k≤B)
    (hA : ∀ i,fanBound B (A i)) : fanBound B (pathChecker L A) := by
  unfold pathChecker
  apply both_fan hB
  · exact ⟨hN,fun v=>equalGate_fan _ _ _ hB (hA _) trivial⟩
  · exact ⟨hk,fun j=>⟨hN,fun u=>⟨hN,fun v=>eitherGate_fan _ _ _ hB ⟨by omega,hA _⟩ (equalGate_fan _ _ _ hB (hA _) trivial)⟩⟩⟩

theorem endpointPortfolio_bounds (L : Layout) {k : Nat} (A : Fin k→Nat→MG) (D B : Nat)
    (hD : ∀ i x,depthBound D (A i x)) (hB : 2≤B) (hN : L.N≤B) (hk : L.k≤B) (hK : k≤B)
    (hA : ∀ i x,fanBound B (A i x)) (v : Nat) :
    depthBound (D+10) (endpointPortfolio L A v) ∧ fanBound B (endpointPortfolio L A v) := by
  constructor
  · intro i
    apply both_depth
    · exact pathChecker_depth _ _ _ (hD i)
    · exact depth_le (by omega : D≤D+8) _ (hD i _)
  · exact ⟨hK,fun i=>both_fan hB (pathChecker_fan _ _ _ hB hN hk (hA i)) (hA i _)⟩

#print axioms eitherGate_depth
#print axioms equalGate_depth
#print axioms pathChecker_depth
#print axioms eitherGate_fan
#print axioms equalGate_fan
#print axioms pathChecker_fan
#print axioms endpointPortfolio_bounds
#print axioms eitherGate_exact
#print axioms equalGate_exact
#print axioms pathChecker_sem
#print axioms pathChecker_forces
#print axioms pathChecker_accepts_real
#print axioms endpointPortfolio_exact
end
end PaperI.HardNative
