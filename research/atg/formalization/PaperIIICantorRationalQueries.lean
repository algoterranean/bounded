import PaperIIICantorUniformPoint
import PaperIIICantorExplicitTail

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms
open scoped Computability
noncomputable section
set_option maxHeartbeats 3000000

def limitBox : BoxCode := ((3,4),(1,4))
def otherBox : BoxCode := ((7,10),(3,10))
def conservativeBox (n:Nat) : BoxCode := ((indexBox n).1,(1,4))

theorem limitBox_valid : validBox limitBox := by norm_num [validBox,limitBox]
theorem otherBox_valid : validBox otherBox := by norm_num [validBox,otherBox]
theorem conservativeBox_valid (n:Nat) : validBox (conservativeBox n) := by
  have h:=indexBox_valid n
  exact ⟨h.1,h.2.1,by norm_num [conservativeBox],by norm_num [conservativeBox]⟩

theorem limitBox_point : rationalPoint limitBox=frontierPoint (1/4) := by
  unfold rationalPoint limitBox frontierPoint boxX boxY rate
  norm_num
theorem otherBox_point : rationalPoint otherBox=frontierPoint (3/10) := by
  unfold rationalPoint otherBox frontierPoint boxX boxY rate
  norm_num
theorem indexBox_point (n:Nat) : rationalPoint (indexBox n)=frontierPoint (fiberIndex n) := by
  unfold rationalPoint frontierPoint
  rw [indexBox_X,indexBox_Y]
theorem conservativeBox_point (n:Nat) :
    rationalPoint (conservativeBox n)=(1-fiberIndex n,1/4) := by
  have h:=indexBox_X n
  unfold rationalPoint conservativeBox
  change (boxX (indexBox n),rate 1 4) = _
  rw [h]
  norm_num [rate]
theorem conservativeBox_prim : Primrec conservativeBox :=
  (Primrec.fst.comp indexBox_prim).pair (Primrec.const (1,4))

theorem conservativeBox_proper (n:Nat) : properPoint (rationalPoint (conservativeBox n)) := by
  rw [conservativeBox_point]
  have h:=fiberIndex_bounds n
  unfold properPoint
  dsimp
  constructor
  · linarith
  · exact ⟨by norm_num,by linarith,by norm_num⟩

theorem conservativeBox_dominates (N n:Nat) (h:N≤n) :
    dominates (rationalPoint (conservativeBox N)) (rationalPoint (indexBox n)) := by
  rw [conservativeBox_point,indexBox_point]
  have hf:=fiberIndex_strictAnti.antitone h
  have hn:=fiberIndex_bounds n
  unfold dominates frontierPoint
  dsimp
  exact ⟨by linarith,hn.1.le⟩

theorem conservativeBox_persists (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (z:FullFormula) (N n:Nat) (h:N≤n)
    (hz:mixedPointTheory p q (rationalPoint (conservativeBox N)) z) :
    mixedPointTheory p q (rationalPoint (indexBox n)) z := by
  apply mixedPoint_mono p q hpq (conservativeBox_proper N) ?_
    (conservativeBox_dominates N n h) hz
  rw [indexBox_point]
  exact cantorFiber_proper {n} _ ((cantorFiber_point {n} n).mpr (by simp))

/-- Every actual theorem of the limit point has a proof in some explicit
rational lower rectangle contained in all later points. This lets the
halting oracle find a safe tail cutoff by an effective search. -/
theorem conservativeBox_exists (p q:Nat) (z:FullFormula)
    (h:mixedPointTheory p q (rationalPoint limitBox) z) :
    ∃ N, mixedPointTheory p q (rationalPoint (conservativeBox N)) z := by
  rw [limitBox_point] at h
  obtain ⟨L,hL,hD⟩:=finite_point_conj p q (frontierPoint (1/4)) z h.2
  refine ⟨probeDenBound L,h.1,?_⟩
  apply Derives.impE
  · exact derives_mono (fun _ hx=>by
      obtain ⟨w,hw,rfl⟩:=hx
      exact ⟨w,Or.inl hw,rfl⟩) hD
  · apply conjunction_intro
    intro x hx
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
    apply Derives.axiomOf
    apply sideGrant_ax
    rw [conservativeBox_point]
    have ht:=fiber_probe_persists a (probeDenBound L) (probeDenBound_sound _ _ ha) (hL a ha)
    rcases a with ⟨b,v⟩
    cases b
    · exact ht
    · exact hL (true,v) ha

/-- A total characteristic halting oracle on paired primitive-recursive
code identifiers and inputs. It is the ordinary universal halting set. -/
def haltingSet : Set Nat :=
  {n | ∃ c : Nat.Partrec.Code, Encodable.encode c=n.unpair.1 ∧ (c.eval n.unpair.2).Dom}

def haltingOracle : Nat→.Nat := setOracle haltingSet

theorem haltingSet_pair (c:Nat.Partrec.Code) (n:Nat) :
    Nat.pair (Encodable.encode c) n∈haltingSet ↔ (c.eval n).Dom := by
  constructor
  · rintro ⟨d,hd,he⟩
    simp only [Nat.unpair_pair] at hd he
    exact (Encodable.encode_injective hd) ▸ he
  · intro h
    exact ⟨c,by simp,by simpa using h⟩

/-- Actual rational point theorem query is computable with one ordinary
halting oracle call uniformly over every rational cut and actual code. -/
theorem rationalPoint_halting_query (p q:Nat) :
    ∃ C:Nat.Partrec.Code, ∀ r,validBox r→∀ z,
      Nat.pair (Encodable.encode C) (Encodable.encode (r,godelFull z)) ∈ haltingSet ↔
      mixedPointTheory p q (rationalPoint r) z := by
  obtain ⟨f,hf,he⟩:=rationalPoint_uniform_semidecision p q
  have hfc : Partrec (fun n : Nat=>f (Denumerable.ofNat (BoxCode×Nat) n)) :=
    hf.comp (Primrec.ofNat (BoxCode×Nat)).to_comp
  obtain ⟨C,hC⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hfc)
  refine ⟨C,fun r hr z=>?_⟩
  rw [haltingSet_pair,hC]
  change (f (Denumerable.ofNat (BoxCode×Nat) (Encodable.encode (r,godelFull z)))).Dom ↔ _
  rw [Denumerable.ofNat_encode]
  exact he r hr z

#print axioms limitBox_point
#print axioms otherBox_point
#print axioms indexBox_point
#print axioms conservativeBox_point
#print axioms conservativeBox_prim
#print axioms conservativeBox_proper
#print axioms conservativeBox_dominates
#print axioms conservativeBox_persists
#print axioms conservativeBox_exists
#print axioms haltingSet_pair
#print axioms rationalPoint_halting_query
end
end ATG.GuardedResourcePrograms
