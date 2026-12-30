import BatchCoverage
namespace ATG.PaperII.BatchModel
open ATG.PaperII

def InfiniteOn (S : Nat → Prop) : Prop := ∀ n, ∃ m, n < m ∧ S m

/-- Every infinite polynomial-time neighborhood supports a fixed
successful generator on an infinite sub-neighborhood. -/
def BRCP (R : Checker) (G : Nat → Nat → List Raw) (H : Nat → Nat → Pack)
    (PSet : (Nat → Prop) → Prop) : Prop :=
  ∀ i S, PSet S → InfiniteOn S →
    ∃ j, InfiniteOn (fun m => S m ∧ ValidPack R m (G i m) (H j m))

structure Region (PSet : (Nat → Prop) → Prop) where
  pred : Nat → Prop
  feasible : PSet pred
  infinite : InfiniteOn pred

variable (R : Checker) (G : Nat → Nat → List Raw) (H : Nat → Nat → Pack)
variable (PSet : (Nat → Prop) → Prop)

def SuccessClosure : Prop :=
  ∀ i j S, PSet S →
    PSet (fun m => S m ∧ ValidPack R m (G i m) (H j m))

noncomputable def choosePack (br : BRCP R G H PSet)
    (i : Nat) (s : Region PSet) : Nat :=
  Classical.choose (br i s.pred s.feasible s.infinite)

theorem choosePack_infinite (br : BRCP R G H PSet)
    (i : Nat) (s : Region PSet) :
    InfiniteOn (fun m => s.pred m ∧ ValidPack R m (G i m)
      (H (choosePack R G H PSet br i s) m)) :=
  Classical.choose_spec (br i s.pred s.feasible s.infinite)

noncomputable def step (br : BRCP R G H PSet)
    (closed : SuccessClosure R G H PSet) (i : Nat) (s : Region PSet) :
    Region PSet :=
  ⟨_, closed i _ s.pred s.feasible, choosePack_infinite R G H PSet br i s⟩

noncomputable def chain (br : BRCP R G H PSet)
    (closed : SuccessClosure R G H PSet) (initial : Region PSet) :
    Nat → Region PSet
  | 0 => initial
  | i+1 => step R G H PSet br closed i (chain br closed initial i)

noncomputable def selected (br : BRCP R G H PSet)
    (closed : SuccessClosure R G H PSet) (initial : Region PSet) (i : Nat) : Nat :=
  choosePack R G H PSet br i (chain R G H PSet br closed initial i)

theorem chain_desc (br : BRCP R G H PSet)
    (closed : SuccessClosure R G H PSet) (initial : Region PSet) :
    ∀ i m, (chain R G H PSet br closed initial (i+1)).pred m →
      (chain R G H PSet br closed initial i).pred m :=
  fun _ _ hm => hm.1

theorem chain_success (br : BRCP R G H PSet)
    (closed : SuccessClosure R G H PSet) (initial : Region PSet) :
    ∀ i m, (chain R G H PSet br closed initial (i+1)).pred m →
      ValidPack R m (G i m) (H (selected R G H PSet br closed initial i) m) :=
  fun _ _ hm => hm.2

/-- Once a real nonprincipal U extends the nested neighborhoods, all
individual roster events hold in U simultaneously. -/
theorem selected_success_U (br : BRCP R G H PSet)
    (closed : SuccessClosure R G H PSet) (initial : Region PSet)
    (U : Large Nat)
    (covers : ∀ i, U.mem (chain R G H PSet br closed initial i).pred) :
    ∀ i, U.mem (fun m => ValidPack R m (G i m)
      (H (selected R G H PSet br closed initial i) m)) :=
  fun i => U.mono (chain_success R G H PSet br closed initial i) (covers (i+1))

/-- A recipe is covered by one fixed whole-fiber roster, not an
individual instance selected after the ultrafilter. -/
def RosterCoverage (recipes : Nat → Recipe Raw) : Prop :=
  ∀ i, ∃ k, ∀ m a, admissible m (recipes i).exponents a →
    (recipes i).eval m a ∈ G k m

theorem whole_fiber_coverage (recipes : Nat → Recipe Raw)
    (coverage : RosterCoverage G recipes) (U : Large Nat)
    (F : Nat → Raw) (rep : Rep U recipes F) :
    ∃ k, U.mem (fun m => F m ∈ G k m) := by
  obtain ⟨i,a,ha,he⟩:=rep
  obtain ⟨k,hk⟩:=coverage i
  refine ⟨k,?_⟩
  apply U.mono _ he
  intro m hm
  rw [hm]
  exact hk m (a m) (ha m)

#print axioms choosePack_infinite
#print axioms chain_desc
#print axioms chain_success
#print axioms selected_success_U
#print axioms whole_fiber_coverage
end ATG.PaperII.BatchModel
