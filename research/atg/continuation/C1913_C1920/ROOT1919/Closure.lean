import Std
namespace Closure

theorem trace_reflect {A : Type} (Member Trace : A → Prop)
    (reflect : (∃ r, Trace r) → ∃ r, Member r ∧ Trace r)
    (ambient : ∃ r, Trace r) : ∃ r, Member r ∧ Trace r := reflect ambient

theorem output_closed {A : Type} (Member Trace : A → Prop) (out : A → A)
    (h : ∃ r, Member r ∧ Trace r) (closed : ∀ r, Member r → Member (out r)) :
    ∃ y, Member y ∧ ∃ r, Trace r ∧ y = out r := by
  obtain ⟨r,hm,ht⟩ := h
  exact ⟨out r,closed r hm,r,ht,rfl⟩

theorem bounded_exists_reflect {A B : Type} (MemberA : A → Prop)
    (MemberB : B → Prop) (Guard : A → Prop) (Track : A → B → Prop)
    (Truth : A → Prop) (sound : ∀ x t, Track x t → Truth x)
    (retrieve : (∃ x t, Guard x ∧ Track x t) →
       ∃ x t, MemberA x ∧ MemberB t ∧ Guard x ∧ Track x t)
    (ambient : ∃ x t, Guard x ∧ Track x t) :
    ∃ x, MemberA x ∧ Guard x ∧ Truth x := by
  obtain ⟨x,t,hx,_,hg,ht⟩ := retrieve ambient
  exact ⟨x,hx,hg,sound x t ht⟩

theorem refuter_trace_blocks {E T F Z : Type}
    (Q : E → F → Z → Prop) (Trace : E → T → Prop)
    (bad : T → F)
    (sound : ∀ e t, Trace e t → ∀ z, ¬Q e (bad t) z)
    (total : ∀ e, ∃ t, Trace e t) :
    ¬∃ e, ∀ f, ∃ z, Q e f z := by
  intro h
  obtain ⟨e,pass⟩ := h
  obtain ⟨t,ht⟩ := total e
  obtain ⟨z,hz⟩ := pass (bad t)
  exact sound e t ht z hz

theorem missing_record_blocks {A B C : Type} (Good : A → B → Prop)
    (Trace : A → C → Prop) (a : A) (t : C)
    (ht : Trace a t) (sound : Trace a t → ∀ b, ¬Good a b) :
    ¬∃ b, Good a b := by
  intro h;obtain ⟨b,hb⟩ := h; exact sound ht b hb

#print axioms trace_reflect
#print axioms output_closed
#print axioms bounded_exists_reflect
#print axioms refuter_trace_blocks
#print axioms missing_record_blocks
end Closure
