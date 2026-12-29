import Std
namespace D2402

-- Actual finite collection of fixed term outputs on all bounded numeric
-- appointments. The complexity-class parallel evaluation premise is external.
def Covered {X W : Type} (Bound : X→Nat)
    (m : Nat) (support : Nat→Nat) (emit : Nat→X→(Nat→Nat)→W)
    (Check : X→W→Prop) (x : X) :=
  ∃ j<m,∃ a:Nat→Nat,(∀ k<support j,a k≤Bound x) ∧ Check x (emit j x a)

def SearchYes {X W : Type} (Bound : X→Nat)
    (m : Nat) (support : Nat→Nat) (emit : Nat→X→(Nat→Nat)→W)
    (Check : X→W→Prop) (Yes : W→Prop) (x : X) :=
  ∃ j<m,∃ a:Nat→Nat,(∀ k<support j,a k≤Bound x) ∧
    Check x (emit j x a) ∧ Yes (emit j x a)

theorem parallel_search_correct {X W : Type} (Bound : X→Nat)
    (m : Nat) (support : Nat→Nat) (emit : Nat→X→(Nat→Nat)→W)
    (Check : X→W→Prop) (Yes : W→Prop) (L : X→Prop)
    (hvalid : ∀ x w,Check x w→(Yes w↔L x))
    (x : X) (hcover : Covered Bound m support emit Check x) :
    SearchYes Bound m support emit Check Yes x ↔ L x := by
  constructor
  · rintro ⟨j,hj,a,ha,hc,hy⟩
    exact (hvalid x _ hc).mp hy
  · intro hl
    obtain ⟨j,hj,a,ha,hc⟩:=hcover
    exact ⟨j,hj,a,ha,hc,(hvalid x _ hc).mpr hl⟩

theorem no_tail_cover_avoid {X W : Type} (length Bound : X→Nat)
    (m : Nat) (support : Nat→Nat) (emit : Nat→X→(Nat→Nat)→W)
    (Check : X→W→Prop)
    (hno : ∀ k,¬∀ x,k≤length x→Covered Bound m support emit Check x)
    (k : Nat) :
    ∃ x,k≤length x ∧ ∀ j<m,∀ a:Nat→Nat,
      (∀ z<support j,a z≤Bound x)→¬Check x (emit j x a) := by
  classical
  by_cases h : ∃ x,k≤length x ∧ ¬Covered Bound m support emit Check x
  · obtain ⟨x,hx,hn⟩:=h
    exact ⟨x,hx,fun j hj a ha hc=>hn ⟨j,hj,a,ha,hc⟩⟩
  · apply False.elim
    apply hno k
    intro x hx
    by_cases hc : Covered Bound m support emit Check x
    · exact hc
    · exact False.elim (h ⟨x,hx,hc⟩)

def Heap (a : Nat) (g I Y : Nat→Bool) : Prop :=
  (∀ j<a,Y (a+j)=I j) ∧
  (∀ v<a,0<v→Y v=(if g v then Y (2*v)&&Y (2*v+1) else Y (2*v)||Y (2*v+1)))

theorem heap_unique (a : Nat) (g I Y Z : Nat→Bool)
    (hy : Heap a g I Y) (hz : Heap a g I Z) :
    ∀ v,0<v→v<2*a→Y v=Z v := by
  have go (r : Nat) : ∀ v,2*a-v=r→0<v→v<2*a→Y v=Z v := by
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro v hr hv hb
      by_cases ha : a≤v
      · have hj : v-a<a := by omega
        have h1:=hy.1 (v-a) hj
        have h2:=hz.1 (v-a) hj
        have he : a+(v-a)=v := by omega
        rw [he] at h1 h2
        exact h1.trans h2.symm
      · have hv' : v<a := by omega
        have c1 : Y (2*v)=Z (2*v) :=
          ih (2*a-2*v) (by omega) (2*v) (by omega) (by omega) (by omega)
        have c2 : Y (2*v+1)=Z (2*v+1) :=
          ih (2*a-(2*v+1)) (by omega) (2*v+1) (by omega) (by omega) (by omega)
        rw [hy.2 v hv' hv,hz.2 v hv' hv,c1,c2]
  intro v hv hb
  exact go _ _ rfl hv hb

-- If complete histories are closed under the actual resource function,
-- no such fixed-poly-time omission can occur in the term hull.
theorem trace_constructor_barrier {X W : Type} (Trace : X→W→Prop)
    (ctor : X→W) (hctor : ∀ x,Trace x (ctor x)) :
    ¬∃ x,∀ w,¬Trace x w := by
  rintro ⟨x,hx⟩
  exact hx (ctor x) (hctor x)

#print axioms parallel_search_correct
#print axioms no_tail_cover_avoid
#print axioms heap_unique
#print axioms trace_constructor_barrier
end D2402
