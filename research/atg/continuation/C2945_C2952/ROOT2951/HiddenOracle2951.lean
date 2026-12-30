import Std

namespace ROOT2951

/-- Fixed-size rational encoding independent of the number of samples:
floor(D*k/M) is at most D and has normalized error strictly below 1/D.
Integer cross multiplication avoids a real-number model. -/
theorem rounded_count {M k D : Nat} (hM : 0 < M) (hk : k ≤ M) :
    (D*k)/M ≤ D ∧ ((D*k)/M)*M ≤ D*k ∧
    D*k < ((D*k)/M+1)*M := by
  have h1 : (D*k)/M ≤ D := by
    apply (Nat.div_le_iff_le_mul hM).2
    exact Nat.le_trans (Nat.mul_le_mul_left D hk) (by
      omega)
  have h2 := Nat.div_mul_le_self (D*k) M
  have h3 : D*k < ((D*k)/M+1)*M := by
    have hr := Nat.mod_lt (D*k) hM
    have he := Nat.mod_add_div (D*k) M
    rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm ((D*k)/M) M]
    omega
  exact ⟨h1,h2,h3⟩

/-- A consistent table map of valid oracle answers extends to a total
valid oracle by choosing the supplied default valid answer on other keys.
No promise about computational cost of the completion is used. -/
theorem oracle_completion {K A : Type} (Valid : K → A → Prop)
    (default : K → A) (hd : ∀ q, Valid q (default q))
    (table : K → Option A)
    (hp : ∀ q a, table q=some a → Valid q a) :
    ∃ Oracle : K → A, (∀ q, Valid q (Oracle q)) ∧
      ∀ q a, table q=some a → Oracle q=a := by
  refine ⟨fun q => (table q).getD (default q),?_,?_⟩
  · intro q
    cases hq : table q with
    | none => simpa [hq] using hd q
    | some a => simpa [hq] using hp q a hq
  · intro q a ha
    simp [ha]

/-- The same fixed-signature positive model cannot satisfy bounded
elementary reflection at an ambient signable positive key. -/
theorem reflected_signature_conflict {F W C : Type}
    (Val : F → W → Prop) (Accept : F → C → Prop)
    (RepF : F → Prop) (RepW : W → Prop) (RepC : C → Prop)
    (safe : ∀ f w c, RepF f → RepW w → RepC c →
       Accept f c → ¬ Val f w)
    {f : F} {w : W} (hf : RepF f) (hw : RepW w) (hv : Val f w)
    (reflection : (∃ c, Accept f c) → ∃ c, RepC c ∧ Accept f c)
    (ambient : ∃ c, Accept f c) : False := by
  obtain ⟨c,hc,ha⟩ := reflection ambient
  exact safe f w c hf hw hc ha hv

/-- If uncapped safety holds on represented inputs, bounded elementary
reflection of any actual finite triple below represented length carriers
extends safety to every triple in the full length hull. -/
theorem hull_safety {F W C : Type}
    (Val : F → W → Prop) (Accept : F → C → Prop)
    (RepF : F → Prop) (RepW : W → Prop) (RepC : C → Prop)
    (HullF : F → Prop) (HullW : W → Prop) (HullC : C → Prop)
    (safe : ∀ f w c, RepF f → RepW w → RepC c →
       Accept f c → ¬ Val f w)
    (reflect : (∃ f w c, HullF f ∧ HullW w ∧ HullC c ∧
        Accept f c ∧ Val f w) →
        ∃ f w c, RepF f ∧ RepW w ∧ RepC c ∧ Accept f c ∧ Val f w) :
    ∀ f w c, HullF f → HullW w → HullC c →
        Accept f c → ¬ Val f w := by
  intro f w c hf hw hc ha hv
  obtain ⟨f',w',c',hf',hw',hc',ha',hv'⟩ :=
    reflect ⟨f,w,c,hf,hw,hc,ha,hv⟩
  exact safe f' w' c' hf' hw' hc' ha' hv'

/-- At most a of b target values are in the domain-a image. Sampling
from a surrounding binary interval of size at most 2b leaves at least
a quarter of all samples as genuine missing targets when b≥2a. -/
theorem miss_quarter {a b image space : Nat}
    (hab : 2*a ≤ b) (hi : image ≤ a) (hs : space ≤ 2*b) :
    space ≤ 4*(b-image) := by omega

/-- Constant loss in sampling probability only increases the substantial
inverse-polynomial exponent by one for n≥4 (cross-multiplied counts). -/
theorem constant_loss {n joint old : Nat} (hn : 4 ≤ n)
    (h : old ≤ 4*joint) : old ≤ n*joint := by
  exact Nat.le_trans h (Nat.mul_le_mul_right joint hn)

#print axioms miss_quarter
#print axioms constant_loss
#print axioms rounded_count
#print axioms oracle_completion
#print axioms reflected_signature_conflict
#print axioms hull_safety
end ROOT2951
