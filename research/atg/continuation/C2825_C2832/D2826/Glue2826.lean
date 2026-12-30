import PaperII
namespace D2826
open ATG.PaperII

def SatAt (f : CNF) (a : Word) : Bool := f.all (fun c => c.any (litTrue a))
def Agree (f : CNF) (a b : Word) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, a[l.zeroBasedName]? = b[l.zeroBasedName]?

theorem agree_clause {c : List Literal} {a b : Word}
    (h : ∀ l ∈ c, a[l.zeroBasedName]? = b[l.zeroBasedName]?) :
    c.any (litTrue a) = c.any (litTrue b) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    have he := h l (by simp)
    have ht : litTrue a l = litTrue b l := by simp [litTrue,he]
    simp only [List.any_cons, ht]
    rw [ih (fun v hv => h v (by simp [hv]))]

theorem agree_formula {f : CNF} {a b : Word} (h : Agree f a b) :
    SatAt f a = SatAt f b := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    have hc := agree_clause (h c (by simp))
    simp only [SatAt,List.all_cons,hc]
    change (c.any (litTrue b) && SatAt cs a) = (c.any (litTrue b) && SatAt cs b)
    rw [ih (fun d hd v hv => h d (by simp [hd]) v hv)]

/-- Literal raw proof of the final merged satisfying assignment. Each
block solution uses the same original names and agrees with the merge
on its incident variables; unused variable slots are padded to original
formulaWidth. -/
theorem actual_glue (blocks : List CNF) (merged : Word)
    (hlen : merged.length = formulaWidth blocks.flatten)
    (hblocks : ∀ f ∈ blocks, ∃ a, Agree f a merged ∧ SatAt f a = true) :
    RawParser.verify (encodeCNF blocks.flatten) (merged++[true]) = true := by
  have hall : ∀ c ∈ blocks.flatten, c.any (litTrue merged) = true := by
    intro c hc
    obtain ⟨f,hf,hc'⟩ := List.mem_flatten.mp hc
    obtain ⟨a,ha,hsa⟩ := hblocks f hf
    rw [agree_formula ha] at hsa
    exact (List.all_eq_true.mp hsa) c hc'
  have hsem : semanticVerify blocks.flatten merged = true := by
    simp only [semanticVerify,hlen,beq_self_eq_true,Bool.true_and]
    exact List.all_eq_true.mpr hall
  exact (RawParser.verify_iff _ _).mpr ⟨merged,rfl,blocks.flatten,rfl,hsem⟩

/-- Messages at an articulation variable encode exactly the compatible
one-bit choice. No list of all full witness combinations is needed. -/
theorem articulation_glue {A B : Type} (left : A→Bool→Prop)
    (right : B→Bool→Prop) :
    (∃ bit a b, left a bit ∧ right b bit) ↔
    ∃ bit, (∃ a, left a bit) ∧ (∃ b, right b bit) := by
  constructor
  · rintro ⟨v,a,b,ha,hb⟩
    exact ⟨v,⟨a,ha⟩,⟨b,hb⟩⟩
  · rintro ⟨v,⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨v,a,b,ha,hb⟩

#print axioms agree_clause
#print axioms agree_formula
#print axioms actual_glue
#print axioms articulation_glue
end D2826
