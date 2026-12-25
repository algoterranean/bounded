import GuardedCantorFiber

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open Set
noncomputable section

def CEAbsent (S : Set Nat) : Prop :=
  ∃ f : Nat→.Nat,Partrec f ∧ ∀ n,(f n).Dom↔n∉S

def indexRat (n : Nat) : Nat×Nat := (10*(n+1)+1,40*(n+1))
def indexBox (n : Nat) : BoxCode :=
  let r:=indexRat n
  ((r.2-r.1,r.2),r)

theorem indexRat_valid (n : Nat) : 0<(indexRat n).1 ∧ (indexRat n).1<(indexRat n).2 := by
  simp [indexRat];omega
theorem indexBox_valid (n : Nat) : validBox (indexBox n) := by
  have h:=indexRat_valid n
  simp [indexBox,validBox,h.1,h.2.le]
  omega

theorem indexRat_value (n : Nat) : rate (indexRat n).1 (indexRat n).2=fiberIndex n := by
  have hn : (n:ℝ)+1≠0 := by positivity
  simp only [indexRat,rate,fiberIndex,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  <;> ring

theorem indexBox_Y (n : Nat) : boxY (indexBox n)=fiberIndex n :=
  indexRat_value n

theorem indexBox_X (n : Nat) : boxX (indexBox n)=1-fiberIndex n := by
  have h:=indexRat_valid n
  rw [←indexRat_value n]
  unfold indexBox boxX rate
  rw [Nat.cast_sub h.2.le]
  rw [sub_div,div_self]
  exact_mod_cast ne_of_gt (h.1.trans h.2)

theorem indexRat_prim : Primrec indexRat :=
  (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 10) Primrec.succ)).pair
    (Primrec.nat_mul.comp (Primrec.const 40) Primrec.succ)
theorem indexBox_prim : Primrec indexBox := by
  have ha:=Primrec.fst.comp indexRat_prim
  have hd:=Primrec.snd.comp indexRat_prim
  exact ((Primrec.nat_sub.comp hd ha).pair hd).pair indexRat_prim

theorem cantorFiber_frontier (S : Set Nat) (u : ResourcePoint) (hu : u∈cantorFiber S) :
    ∃ x,u=frontierPoint x := by
  rcases hu with h|⟨x,hx,rfl⟩
  · rcases List.mem_cons.mp (show u∈[frontierPoint (1/4),frontierPoint (3/10)] by simpa using h) with rfl|h
    · exact ⟨1/4,rfl⟩
    · have he : u=frontierPoint (3/10) := by simpa using h
      exact ⟨3/10,he⟩
  · exact ⟨x,rfl⟩

/-- A singleton rational lower box on the frontier meets the compact
family exactly at the isolated selected coordinate. -/
theorem indexBox_avoid_iff (S : Set Nat) (n : Nat) :
    boxAvoid (cantorFiber S) (indexBox n) ↔ n∉S := by
  constructor
  · intro h hn
    have hbad:=h (frontierPoint (fiberIndex n)) ((cantorFiber_point S n).mpr hn)
    rw [indexBox_X,indexBox_Y] at hbad
    simpa [frontierPoint] using hbad
  · intro h u hu
    obtain ⟨x,rfl⟩:=cantorFiber_frontier S u hu
    rw [indexBox_X,indexBox_Y]
    unfold frontierPoint
    dsimp
    by_contra! hbad
    have he : x=fiberIndex n := by linarith [hbad.1,hbad.2]
    subst x
    exact h ((cantorFiber_point S n).mp hu)

theorem cantorFiber_boxes_imply_CEAbsent (S : Set Nat) (h : CEBoxAvoid (cantorFiber S)) :
    CEAbsent S := by
  obtain ⟨f,hf,he⟩:=h
  exact ⟨fun n=>f (indexBox n),hf.comp indexBox_prim.to_comp,
    fun n=>(he _ (indexBox_valid n)).trans (indexBox_avoid_iff S n)⟩

theorem cantorFiber_effective_implies_CEAbsent (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S : Set Nat) (h : GodelEnumerable (cantorFiberTheory p q S)) : CEAbsent S :=
  cantorFiber_boxes_imply_CEAbsent S (common_enumeration_recovers_boxes p q hpq _
    (cantorFiber_proper S) h)

#print axioms indexRat_value
#print axioms indexBox_prim
#print axioms indexBox_avoid_iff
#print axioms cantorFiber_effective_implies_CEAbsent
end
end ATG.GuardedResourcePrograms
