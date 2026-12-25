import PaperIHardPathPortfolio

/-! Combine the actual compiled output candidates with the checked PMM
endpoint selector. All data-bearing gates use the same static layout.
The only remaining standard lower-bound obstruction is genuine matching
product hardness for the charged small-gate circuit class. -/
namespace PaperI.HardNative
open ATG.GuardedGateCompiler ATG.GuardedAdvicePrograms ATG.GuardedAdviceEncoding ATG.CoordinateResourcePrograms ATG.NonstandardStrings
open ATG.PaperII ATG.PaperII.RawParser PaperI.Native
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem hardProgramGate_independent (L : Layout) (v : Nat) (H : Nat→Nat) (n r k : Nat)
    (a : Nat→Nat) (t : AProgram) (x : Nat) :
    hardProgramGate (nextConst L v) H n r k a t x=hardProgramGate L H n r k a t x := by
  unfold hardProgramGate
  have he : packedInputGate (nextConst L v) r k a=packedInputGate L r k a := by
    funext j i; simp [packedInputGate,packedGate_independent]
  rw [he]

theorem eitherGate_safe (a b : MG) (K : Nat) (ha : noMod a ∧ smallBound K a) (hb : noMod b ∧ smallBound K b) :
    noMod (eitherGate a b) ∧ smallBound K (eitherGate a b) := by
  constructor <;> intro i <;> dsimp [eitherGate] <;> split <;> first | exact ha.1 | exact ha.2 | exact hb.1 | exact hb.2

theorem bothGate_safe (a b : MG) (K : Nat) (ha : noMod a ∧ smallBound K a) (hb : noMod b ∧ smallBound K b) :
    noMod (both a b) ∧ smallBound K (both a b) := by
  constructor <;> intro i <;> dsimp [both] <;> split <;> first | exact ha.1 | exact ha.2 | exact hb.1 | exact hb.2

theorem equalGate_safe (a b : MG) (K : Nat) (ha : noMod a ∧ smallBound K a) (hb : noMod b ∧ smallBound K b) :
    noMod (equalGate a b) ∧ smallBound K (equalGate a b) :=
  eitherGate_safe _ _ _ (bothGate_safe _ _ _ ha hb) (bothGate_safe _ _ _ ha hb)

theorem pathChecker_safe (L : Layout) (A : Nat→MG) (K : Nat) (hA : ∀ x,noMod (A x) ∧ smallBound K (A x)) :
    noMod (pathChecker L A) ∧ smallBound K (pathChecker L A) := by
  unfold pathChecker
  apply bothGate_safe _ _ _
  · constructor <;> intro v
    · exact (equalGate_safe (A (pathIndex L 0 v.val)) (.const (decide (v.val=0))) K (hA _) ⟨trivial,trivial⟩).1
    · exact (equalGate_safe (A (pathIndex L 0 v.val)) (.const (decide (v.val=0))) K (hA _) ⟨trivial,trivial⟩).2
  · constructor <;> intro j u v
    · exact (eitherGate_safe (.neg (A (pathIndex L j.val u.val))) _ K (hA (pathIndex L j.val u.val)) (equalGate_safe (A (pathIndex L (j.val+1) v.val)) (.read 0 (edgeAddr L.N j.val u.val v.val)) K (hA _) ⟨trivial,trivial⟩)).1
    · exact (eitherGate_safe (.neg (A (pathIndex L j.val u.val))) _ K (hA (pathIndex L j.val u.val)) (equalGate_safe (A (pathIndex L (j.val+1) v.val)) (.read 0 (edgeAddr L.N j.val u.val v.val)) K (hA _) ⟨trivial,trivial⟩)).2

theorem portfolio_safe (L : Layout) {k : Nat} (A : Fin k→Nat→MG) (v K : Nat)
    (hA : ∀ i x,noMod (A i x) ∧ smallBound K (A i x)) :
    noMod (endpointPortfolio L A v) ∧ smallBound K (endpointPortfolio L A v) := by
  constructor <;> intro i
  · exact (bothGate_safe _ _ K (pathChecker_safe L (A i) K (hA i)) (hA _ _)).1
  · exact (bothGate_safe _ _ K (pathChecker_safe L (A i) K (hA i)) (hA _ _)).2

def advicePortfolio (L : Layout) (H : Nat→Nat) (n r k : Nat) {c : Nat}
    (t : Fin c→AProgram) (a : Fin c→Nat→Nat) (v : Nat) : MG :=
  endpointPortfolio L (fun i=>hardProgramGate L H n r k (a i) (t i)) v

theorem advicePortfolio_exact (L : Layout) (F : Fits L) (H : Nat→Nat) (n r k : Nat) {c : Nat}
    (t : Fin c→AProgram) (a : Fin c→Nat→Nat) (v : Nat) (hv : v<L.N)
    (hr : (joined L).length=r) (hk : ∀ i,support (t i)≤k) (ha : ∀ i j,j<k→a i j≤T r)
    (hn : packSize r k≤n+2)
    (hcover : ∃ i,verify (encodeCNF (pathCNF L)) (getS (runA 1 H n (joined L) (a i) (t i)))=true) :
    holds 1 (EdgeInput L.N L.next) (advicePortfolio L H n r k t a v)↔v=pathVertex L L.k := by
  apply endpointPortfolio_exact L F _ _ _ hv
  obtain ⟨i,hi⟩:=hcover
  refine ⟨i,pathChecker_accepts_real L F _ _ (fun x=>?_ ) hi⟩
  exact hardProgramGate_exact L F H n r k (a i) (t i) x hr (hk i) (ha i) hn

theorem advicePortfolio_safe (L : Layout) (H : Nat→Nat) (n r k : Nat) {c : Nat}
    (t : Fin c→AProgram) (a : Fin c→Nat→Nat) (v : Nat) :
    noMod (advicePortfolio L H n r k t a v) ∧ smallBound (H n) (advicePortfolio L H n r k t a v) := by
  apply portfolio_safe
  intro i x
  have h:=hardProgramGate_bounds L H n r k (a i) (t i) x
  exact ⟨h.2.2.2,h.2.2.1⟩

#print axioms hardProgramGate_independent
#print axioms eitherGate_safe
#print axioms bothGate_safe
#print axioms equalGate_safe
#print axioms pathChecker_safe
#print axioms portfolio_safe
#print axioms advicePortfolio_exact
#print axioms advicePortfolio_safe
end
end PaperI.HardNative
