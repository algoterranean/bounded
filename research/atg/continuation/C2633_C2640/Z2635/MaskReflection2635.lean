import Std
namespace MaskReflection2635

/-- A maximal YES mask is complete if any ambient omitted YES gives
one reflected old actual witness with a legitimate count-increasing append. -/
theorem mask_exact {I W L : Type} (sat selected : I → Prop)
    (Valid : W → Prop) (Count : W → L) (greater : L → L → Prop)
    (w : W) (_hw : Valid w)
    (maximal : ∀ z,Valid z → ¬ greater (Count w) (Count z))
    (realYes : ∀ i,selected i → sat i)
    (reflect_append : (∃ i,sat i ∧ ¬selected i) →
      ∃ z,Valid z ∧ greater (Count w) (Count z)) :
    ∀ i,selected i ↔ sat i := by
  classical
  intro i
  constructor
  · exact realYes i
  · intro hi
    by_cases hs : selected i
    · exact hs
    · obtain ⟨z,hz,hmore⟩:=reflect_append ⟨i,hi,hs⟩
      exact False.elim (maximal z hz hmore)

/-- One true ambient existential query must reflect positively into the
old tail model because an actual ordinary EF proof of its negation would
contradict the ambient witness. No bound on the negative proof is used. -/
theorem tail_reflect {W : Type} (Old : W → Prop)
    (Check : W → Prop) (NegProof : Prop)
    (tail : (∃ w,Old w ∧ Check w) ∨ NegProof)
    (sound : NegProof → ¬ ∃ w,Check w)
    (ambient : ∃ w,Check w) :
    ∃ w,Old w ∧ Check w := by
  rcases tail with h|h
  · exact h
  · exact False.elim (sound h ambient)

/-- A shorter ambient receipt would yield a bounded existential witness
under the old receipt code. Reflection upgrades internal to ambient minimum. -/
theorem reflected_minimum {P L : Type} (Old : P → Prop)
    (Check : P → Prop) (len : P → L) (lt : L → L → Prop)
    (p : P) (_hp : Old p ∧ Check p)
    (minimum : ∀ q,Old q → Check q → ¬ lt (len q) (len p))
    (reflect : (∃ q,Check q ∧ lt (len q) (len p)) →
      ∃ q,Old q ∧ Check q ∧ lt (len q) (len p)) :
    ∀ q,Check q → ¬ lt (len q) (len p) := by
  intro q hq hlt
  obtain ⟨r,hr,hc,hl⟩:=reflect ⟨q,hq,hlt⟩
  exact minimum r hr hc hl

#print axioms reflected_minimum
#print axioms mask_exact
#print axioms tail_reflect
end MaskReflection2635
