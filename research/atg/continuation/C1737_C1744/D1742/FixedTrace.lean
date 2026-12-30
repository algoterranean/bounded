import PaperI
open PaperI.Native

theorem stablePacked (a b : Code) (h : a.q = b.q) (F : Bits) (t : Nat)
    (Z : List Config) :
    packTrace .decision a.q F.length t (rankRows a.q)
      (Z.map (encodeWire .decision a.q F.length t)) =
    packTrace .decision b.q F.length t (rankRows b.q)
      (Z.map (encodeWire .decision b.q F.length t)) := by
  rw [h]

theorem chainTransfer (f g : Config → Config) (Z : List Config)
    (hc : Chain f Z) (h : ∀ c ∈ Z, f c = g c) : Chain g Z := by
  induction Z with
  | nil => trivial
  | cons a as ih =>
    cases as with
    | nil => trivial
    | cons b bs =>
      constructor
      · exact hc.1.trans (h a (by simp))
      · exact ih hc.2 (by intro c hm; exact h c (by simp [hm]))

theorem rowTransfer (a b : Code) (F : Bits) (t : Nat) (Z : List Config)
    (ha : RowsSem .decision (some a) F t Z)
    (hi : initial .decision (some a) t = initial .decision (some b) t)
    (hs : ∀ c ∈ Z, step .decision (some a) F c = step .decision (some b) F c) :
    RowsSem .decision (some b) F t Z :=
  ⟨ha.1, ha.2.1.trans (congrArg some hi), chainTransfer _ _ _ ha.2.2 hs⟩

#print axioms stablePacked
#print axioms chainTransfer
#print axioms rowTransfer
