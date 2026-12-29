import Std

theorem delayedDependency (q B L m : Nat)
    (hq : q≤B) (hB : B<m) (hL : B<L) : q<m ∧ q<L :=
  ⟨Nat.lt_of_le_of_lt hq hB,Nat.lt_of_le_of_lt hq hL⟩

theorem cannotReadFuture (read cap future : Nat)
    (hread : read≤cap) (hfuture : cap<future) : read≠future :=
  Nat.ne_of_lt (Nat.lt_of_le_of_lt hread hfuture)

theorem priorUnchanged (A V : Type) (old new : A→V)
    (queries : List A) (changed : A)
    (outside : changed ∉ queries)
    (same : ∀ a,a≠changed→old a=new a) :
    ∀ a ∈ queries, old a=new a := by
  intro a ha
  apply same
  intro he
  exact outside (he ▸ ha)

theorem separateYES (sat sign witness : Prop)
    (hs : sign↔sat) (hw : sat→witness) :
    sign→witness := fun h=>hw (hs.mp h)

theorem clockDom (t n base : Nat)
    (h : t≤2^n) (hb : 2≤base) : t≤base^n :=
  Nat.le_trans h (Nat.pow_le_pow_left hb n)

#print axioms delayedDependency
#print axioms cannotReadFuture
#print axioms priorUnchanged
#print axioms separateYES
#print axioms clockDom
