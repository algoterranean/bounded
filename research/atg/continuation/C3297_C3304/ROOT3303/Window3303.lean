import Std
namespace Root3303
/-- Paid universal menu: both native code length and internal degree are
    covered at the same security length, with no fixed-degree premise. -/
theorem simultaneousMenu (m d N c : Nat) (hc : 1 ≤ c) :
    m ≤ (m+d+N+2)^c ∧ d ≤ (m+d+N+2)^c := by
  have h : m+d+N+2 ≤ (m+d+N+2)^c := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<m+d+N+2) hc
  omega

/-- If a particular good candidate would invert every true image, failure
    on one image rules out the entire stated good-window condition. -/
theorem failureForEvery {E I O : Type}
    (inMenu : E→Prop) (good : E→Prop) (image : I→O)
    (invert : O→Option I)
    (hall : ∀ e, inMenu e → good e → ∀ x, ∃ y, invert (image x)=some y ∧ image y=image x)
    (hard : ∃ x, ¬∃ y, invert (image x)=some y ∧ image y=image x) :
    ∀ e, inMenu e → ¬good e := by
  intro e he hg
  obtain ⟨x,hx⟩ := hard
  exact hx (hall e he hg x)

/-- If a sign-sound actual solver has a fault in a window, the fault
    is a timeout, not a wrong sign. This is an abstract local kernel. -/
theorem timeoutOnly {X : Type} (legal : X→Prop) (run : X→Option Bool)
    (truth : X→Bool)
    (sound : ∀ x b, legal x → run x=some b → b=truth x)
    (h : ∃ x, legal x ∧ run x≠some (truth x)) :
    ∃ x, legal x ∧ run x=none := by
  obtain ⟨x,hx,hbad⟩ := h
  refine ⟨x,hx,?_⟩
  cases hrun : run x with
  | none => rfl
  | some b =>
    exact False.elim (hbad (hrun.trans (congrArg some (sound x b hx hrun))))

/-- Finite bounded search reduces existence of a fault to a computed
    Boolean. Its universal correctness can be a true Π1 law in PA;
    no proof of that law in bare PA is claimed. -/
def scan {X:Type} (bad:X→Bool) (xs:List X) : Option X :=
  xs.find? bad

theorem scanWitness {X:Type} (bad:X→Bool) (xs:List X)
    (h:∃ x∈xs,bad x=true) : ∃ x, scan bad xs=some x ∧ bad x=true := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha:bad a=true
    · exact ⟨a,by simp [scan,List.find?,ha],ha⟩
    · have h' : ∃ x∈xs,bad x=true := by
        obtain ⟨x,hx,hb⟩ := h
        simp only [List.mem_cons] at hx
        rcases hx with e|hm
        · subst x; contradiction
        · exact ⟨x,hm,hb⟩
      obtain ⟨x,he,hb⟩ := ih h'
      refine ⟨x,?_,hb⟩
      simpa [scan,List.find?,ha] using he

#print axioms simultaneousMenu
#print axioms failureForEvery
#print axioms timeoutOnly
#print axioms scanWitness
end Root3303
