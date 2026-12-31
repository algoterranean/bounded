import Std
namespace ATG.Witness3218

def lit (p b : Bool) : Bool := if p then b else !b
def andGate (a b w : Bool) : Bool :=
  ((!w)||a) && ((!w)||b) && (w||(!a)||(!b))
def xorGate (a b w : Bool) : Bool :=
  (a||b||(!w)) && (a||(!b)||w) &&
  ((!a)||b||w) && ((!a)||(!b)||(!w))

theorem andGate_exact (a b w : Bool) :
    andGate a b w=true ↔ w=(a&&b) := by
  cases a <;> cases b <;> cases w <;> decide

theorem xorGate_exact (a b w : Bool) :
    xorGate a b w=true ↔ w=Bool.xor a b := by
  cases a <;> cases b <;> cases w <;> decide

-- The two FP open witness inclusions are precisely the data needed
-- to transport an existential represented relation, without machine clocks.
theorem represented_exists {X Y W V:Type}
    (r:X→W→Prop)(s:Y→V→Prop)(F:X→Y)
    (up:X→W→V)(down:X→V→W)
    (x:X)(hu:∀ w,r x w→s (F x) (up x w))
    (hd:∀ v,s (F x) v→r x (down x v)) :
    (∃ w,r x w)↔(∃ v,s (F x) v) := by
  constructor
  · rintro ⟨w,hw⟩;exact ⟨up x w,hu w hw⟩
  · rintro ⟨v,hv⟩;exact ⟨down x v,hd v hv⟩

theorem represented_no {X Y W V:Type}
    (r:X→W→Prop)(s:Y→V→Prop)(F:X→Y)(up:X→W→V)
    (x:X)(hu:∀ w,r x w→s (F x) (up x w))
    (hn:∀v,¬s (F x) v) :
    ∀w,¬r x w := fun w hw=>hn (up x w) (hu w hw)

-- Abstract sign-correctness part only; positive solver certificate need
-- not reproduce target witness exactly, it projects by down.
theorem represented_correct_sign {X Y W V:Type}
    (r:X→W→Prop)(s:Y→V→Prop)(F:X→Y)
    (up:X→W→V)(down:X→V→W)(x:X)(sign:Bool)
    (hu:∀w,r x w→s (F x) (up x w))
    (hd:∀v,s (F x) v→r x (down x v))
    (h:if sign then ∃v,s (F x) v else ∀v,¬s (F x) v) :
    if sign then ∃w,r x w else ∀w,¬r x w := by
  cases sign
  · simp only [Bool.false_eq_true,if_false] at h ⊢
    exact represented_no r s F up x hu h
  · simp only [if_true] at h ⊢
    exact (represented_exists r s F up down x hu hd).mpr h

#print axioms andGate_exact
#print axioms xorGate_exact
#print axioms represented_exists
#print axioms represented_no
#print axioms represented_correct_sign
end Witness3218
