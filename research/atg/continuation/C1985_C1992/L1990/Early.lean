import Std

theorem earlyRootPresent (G : Nat → Nat) (x y B : Nat)
    (h : x < B) (hy : G x=y) : ∃ i, i < B ∧ G i=y :=
  ⟨x,h,hy⟩

theorem finalRootTransport (A B C : Type) (G : A → B) (decode : B → C)
    (y : C) (pack : B) (root : A) (h : G root=pack)
    (hp : decode pack=y) : decode (G root)=y := by rw [h,hp]

theorem terminalSafe (sat pos neg : Prop)
    (hp : pos → sat) (hn : neg → ¬sat) : ¬(pos ∧ neg) := by
  intro H
  exact hn H.right (hp H.left)

theorem dovetailCovered (depth root cost s : Nat)
    (hd : depth≤s) (hr : root≤s) (hc : cost≤s) :
    depth≤s ∧ root≤s ∧ cost≤s := ⟨hd,hr,hc⟩

theorem chooseFuel (r i cost : Nat) :
    ∃ fuel, r≤fuel ∧ i≤fuel ∧ cost≤fuel := by
  refine ⟨r+i+cost, ?_, ?_, ?_⟩ <;> omega

#print axioms earlyRootPresent
#print axioms finalRootTransport
#print axioms terminalSafe
#print axioms dovetailCovered
#print axioms chooseFuel
