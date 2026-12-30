import PaperII
import Mathlib.Data.Finset.Card
namespace MissedFamily3145
open ATG.PaperII

def target (x:List Bool) : CNF := [x.map fun b=>⟨0,!b⟩]
def raw (x:List Bool) : Word := encodeCNF (target x)

theorem litmap_injective (a b:List Bool)
    (h:a.map (fun z=> (⟨0,!z⟩:Literal))=b.map (fun z=> (⟨0,!z⟩:Literal))) :
    a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨he,ht⟩:=h
      have hp:=congrArg Literal.positive he
      simp only at hp
      have hxy:x=y := by cases x <;> cases y <;> simp_all
      rw [hxy,ih _ ht]

theorem raw_injective : Function.Injective raw := by
  intro a b h
  have he : target a=target b := RawParser.formula_encoding_injective h
  unfold target at he
  simp only [List.cons.injEq,true_and,and_true] at he
  exact litmap_injective a b he

theorem target_witness (x:Bool)(xs:List Bool) :
    semanticVerify (target (x::xs)) [!x]=true := by
  apply (Selector.semantic_iff _ _).mpr
  constructor
  · apply Nat.le_antisymm
    · have hc : ((x::xs).map fun b=>(⟨0,!b⟩:Literal))∈target (x::xs) := by simp [target]
      have ht:=Selector.literal_lt_width hc (show (⟨0,!x⟩:Literal)∈(x::xs).map (fun b=>⟨0,!b⟩) by simp)
      simpa using Nat.succ_le_of_lt ht
    · apply Selector.width_le
      intro c hc l hl
      simp [target] at hc
      subst c
      change l ∈ (x::xs).map (fun b=>(⟨0,!b⟩:Literal)) at hl
      obtain ⟨b,_,rfl⟩:=List.mem_map.mp hl
      simp
  · intro c hc
    simp [target] at hc
    subst c
    refine ⟨⟨0,!x⟩,by simp,?_⟩
    simp [litTrue]

/-- A source matched to at most r literal raw keys can cover at most r
    distinct switch inputs, since each has its own unique missed raw. -/
theorem cover_bound (S:Finset (List Bool))(keys:List Word)
    (h:∀ x∈S,raw x∈keys) : S.card≤keys.length := by
  classical
  have hsub : S.image raw ⊆ keys.toFinset := by
    intro k hk
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hk
    exact List.mem_toFinset.mpr (h x hx)
  calc
    S.card = (S.image raw).card := (Finset.card_image_of_injective _ raw_injective).symm
    _ ≤ keys.toFinset.card := Finset.card_le_card hsub
    _ ≤ keys.length := List.toFinset_card_le keys

theorem support_charge (S:Finset (List Bool))(keys:List Word)(h charge:Nat)
    (hs:2^(h-charge)≤S.card) (hc:∀ x∈S,raw x∈keys) :
    2^(h-charge)≤keys.length := le_trans hs (cover_bound S keys hc)

theorem one_round_no_nonzero (z x:List Bool)(k:Word)
    (hz:raw z=k)(hx:raw x=k) : z=x := raw_injective (hz.trans hx.symm)

#print axioms litmap_injective
#print axioms raw_injective
#print axioms target_witness
#print axioms cover_bound
#print axioms support_charge
#print axioms one_round_no_nonzero
end MissedFamily3145
