import PaperIVBalancedGateSem1083

/-! Actual append-only pinning of a circuit descriptor in every V0
model. A zero coordinate is constrained by z xor z=z, and requested
output t by t xor chart=z. No assignment enumeration or extra oracle. -/
namespace ATG.PaperIVBalanced1083
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082

def pinRows (M : Model) (m : M.Num) := suc M (suc M m)
def appendTableBit (u r m z p : E) : P :=
  or (and (lt u (mul m (dim r))) (bit u 0))
    (or (eq u (index r m z)) (eq u (index r (succ m) p)))

def AppTable (M : Model) (r m z p : M.Num) (X Y : M.Str) : Prop :=
  ∀ k,strict M k (pinRows M m)→∀ a,M.le a r→
    (tableM M r k a Y ↔ (strict M k m ∧ tableM M r k a X) ∨ (k=m ∧ a=z) ∨ (k=suc M m ∧ a=p))

theorem appendTable_exists (M : Model) (HV : Satisfies M V0.Axiom) (r m z p : M.Num)
    (X : M.Str) (hz : M.le z r) (hp : M.le p r) : ∃ Y,AppTable M r m z p X Y := by
  let s : SEnv M:=fun _=>X
  let n : NEnv M:=fun j=>if j=0 then r else if j=1 then m else if j=2 then z else p
  let F:=basic_facts M HV s
  let D:=suc M r
  let b:=M.mul (pinRows M m) D
  obtain ⟨Y,hY,h⟩:=comprehension_of_satisfies M HV
    ((appendTableBit (free 0) (free 1) (free 2) (free 3) (free 4)) 0) n s b
  have h' (u : M.Num) (hu : strict M u b) :
      M.bit u Y ↔ (strict M u (M.mul m D) ∧ M.bit u X) ∨
        u=indexM M r m z ∨ u=indexM M r (suc M m) p := by
    have hh:=h u hu
    simpa [appendTableBit,index,indexM,dim,free,lt,eq,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      add,mul,one,succ,Eval,evalTerm,push,evalNatTerm_generic,strict,suc,n,s,D] using hh
  refine ⟨Y,?_⟩
  intro k hk a ha
  have ha' := (F.B11 _ _).mp ha
  have hbound : strict M (indexM M r k a) b :=
    strict_le_trans F HV s _ _ _ (rect_inside_general F HV s k k a D (le_refl F _) ha')
      (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hk))
  unfold tableM
  rw [h' _ hbound]
  have hold : strict M (indexM M r k a) (M.mul m D) ↔ strict M k m := by
    constructor
    · intro hlt
      have hkm : M.le k m := by
        rcases F.B10 k m with h|h
        · exact h
        · have hlow : M.le (M.mul m D) (indexM M r k a) :=
            le_trans F HV s _ _ _ (mul_mono F HV s _ _ _ h) (F.B8 _ _)
          exact False.elim (hlt.2 (F.B7 _ _ hlt.1 hlow))
      refine ⟨hkm,?_⟩
      intro he
      subst k
      exact hlt.2 (F.B7 _ _ hlt.1 (F.B8 _ _))
    · intro hlt
      exact strict_le_trans F HV s _ _ _ (rect_inside_general F HV s k k a D (le_refl F _) ha')
        (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hlt))
  have hlast (j q : M.Num) (hq : M.le q r) :
      indexM M r k a=indexM M r j q ↔ k=j ∧ a=q := by
    constructor
    · exact rect_unique_general F HV s k j a q D ha' ((F.B11 _ _).mp hq)
    · rintro ⟨rfl,rfl⟩;rfl
  rw [hold,hlast m z hz,hlast (suc M m) p hp]

theorem appendTag_exists (M : Model) (HV : Satisfies M V0.Axiom) (m : M.Num) (X : M.Str) :
    ∃ Y,∀ k,strict M k (pinRows M m)→(M.bit k Y ↔ strict M k m ∧ M.bit k X) := by
  let n : NEnv M := fun _=>m
  let s : SEnv M := fun _=>X
  obtain ⟨Y,hy,h⟩:=comprehension_of_satisfies M HV
    ((and (lt (free 0) (free 1)) (bit (free 0) 0)) 0) n s (pinRows M m)
  refine ⟨Y,?_⟩
  intro k hk
  simpa [lt,bit,free,PaperI.NativeFormula.and,Eval,evalTerm,push,strict,n,s] using h k hk

theorem pin_row_cases (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (k m : M.Num) (hk : strict M k (pinRows M m)) :
    strict M k m ∨ k=m ∨ k=suc M m := by
  let F:=basic_facts M HV s
  have hk' := (F.B11 _ _).mpr hk
  by_cases he:k=suc M m
  · exact Or.inr (Or.inr he)
  · have hlt : strict M k (suc M m):=⟨hk',he⟩
    have hkm: M.le k m := (F.B11 _ _).mpr hlt
    by_cases he':k=m
    · exact Or.inr (Or.inl he')
    · exact Or.inl ⟨hkm,he'⟩

end ATG.PaperIVBalanced1083
