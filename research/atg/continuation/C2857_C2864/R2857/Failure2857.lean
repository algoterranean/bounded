import Reflect2849
namespace R2857
open ATG.PaperII ATG.PaperII.Loader ATG.PaperII.PCMNativeCert PaperI.Native R2849

-- Original marked-input legal-machine two-sided terminal condition,
-- not a signed UNSAT certificate: a NO excludes submitted w only.
def reply (F submitted : Word) (c : Cert) (a : Word) : Prop :=
  deg c=1 ∧
  ((decision (markedCode .decision (payloadCode F)) (mark F) c=some true ∧
    RawParser.verify (mark F) a=true) ∨
   (decision (markedCode .decision (payloadCode F)) (mark F) c=some false ∧
    RawParser.verify (mark F) submitted=false))

theorem reply_feasible_iff (F submitted : Word) :
    (∃ c a,reply F submitted c a) ↔ ∃ a,RawParser.verify (mark F) a=true := by
  constructor
  · rintro ⟨c,a,_,h|h⟩
    · exact ⟨a,h.2⟩
    · have hc:=all_accepted_yes F F c false h.1
      exact False.elim (by cases hc.2)
  · rintro ⟨a,ha⟩
    obtain ⟨c,ht,hd,hc⟩:=one_cert F F
    exact ⟨c,a,hd,Or.inl ⟨hc,ha⟩⟩

def localFailure (F : Word) : Prop := ¬∃ c a,reply F [] c a

theorem failure_iff_unsat (F : Word) :
    localFailure F ↔ ¬∃ a,RawParser.verify (mark F) a=true :=
  not_congr (reply_feasible_iff F [])

-- A standard sound theory certificate of the *universal generated
-- native failure* licenses an actual refutation for each output.
-- The theory's syntactic proof checker/trace compiler are external.
def generatedFailure (G : Nat → Word → Prop) : Prop :=
  ∀ n F,G n F → localFailure F

theorem generated_sound {G : Nat → Word → Prop}
    (h : generatedFailure G) {n F} (hG : G n F) :
    ¬∃ a,RawParser.verify (mark F) a=true :=
  (failure_iff_unsat F).mp (h n F hG)

theorem generated_complete {G : Nat → Word → Prop}
    (h : ∀ n F,G n F → ¬∃ a,RawParser.verify (mark F) a=true) :
    generatedFailure G :=
  fun n F hG => (failure_iff_unsat F).mpr (h n F hG)

-- Exact quantifier bridge for the external universal theory-certified
-- proof system. If a single checked proof of the uniform native
-- theorem gives polynomial-size system certificates for every n,
-- infinitely-often arbitrary-exponent certificate hardness forbids it.
theorem hard_family_no_uniform_cert {Proof : Type}
    (valid : Nat → Proof → Prop) (size : Proof → Nat)
    (hard : ∀ k : Nat, ∃ n,∀ p,valid n p → (n+2)^k < size p)
    (short : ∃ k : Nat, ∀ n, ∃ p,valid n p ∧ size p≤(n+2)^k) :
    False := by
  obtain ⟨k,hk⟩:=short
  obtain ⟨n,hn⟩:=hard k
  obtain ⟨p,hp,hs⟩:=hk n
  have h:=hn p hp
  omega

#print axioms reply_feasible_iff
#print axioms failure_iff_unsat
#print axioms generated_sound
#print axioms generated_complete
#print axioms hard_family_no_uniform_cert
end R2857
