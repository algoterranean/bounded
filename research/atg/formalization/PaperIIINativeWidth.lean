import PaperIIINativeAllDNF

namespace ATGPaperIIINativeWidth
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIINativeSelectorEdge ATGPaperIIINativePlan ATGPaperIIINativeFieldFormula ATGPaperIIINativeAllEdge
open ATG.GuardedResourcePrograms

def selLimit (M : Model) (B : M.Num) := selectorKeyM M ⟨B,B,B,B,B,B,B,B⟩
def railLimit (M : Model) (B : M.Num) := pairM M B B
def extraLimit (M : Model) (B : M.Num) := suc M (railLimit M B)
def fullWidth (M : Model) (B : M.Num) := suc M (pairM M (selLimit M B) (extraLimit M B))

variable {M : Model} (BF : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include BF HV s

theorem selectorKey_bound (B : M.Num) (S : Selector M) (h : SelectorBound M B S) :
    M.le (selectorKeyM M S) (selLimit M B) := by
  obtain ⟨hc,hh,h0,h1,hl,ha,hd0,hd1⟩ := h
  unfold selectorKeyM selLimit
  exact pairM_mono BF HV s _ _ _ _ hc
    (pairM_mono BF HV s _ _ _ _ hh
      (pairM_mono BF HV s _ _ _ _ h0
        (pairM_mono BF HV s _ _ _ _ h1
          (pairM_mono BF HV s _ _ _ _ hl
            (pairM_mono BF HV s _ _ _ _ ha (pairM_mono BF HV s _ _ _ _ hd0 hd1))))))

theorem static_descriptor_bound (B q n T z : M.Num) (F : M.Str) (S : Selector M)
    (hq : M.le (suc M q) B) (hn : M.le (suc M n) B) (hT : M.le T B) (h3 : M.le (nv M 3) B)
    (H : StaticSelected M q n T z F S) :
    SelectorBound M B S := by
  obtain ⟨hc,hh,h0i,h0T,h1i,h1T,hli,hlT,ha,hA,hd0,hd1⟩ := H
  have h2 := le_trans BF HV s _ _ _ (nv_le BF 2 3 (by decide)) h3
  exact ⟨le_trans BF HV s _ _ _ hc hq,le_trans BF HV s _ _ _ hh hn,
    le_trans BF HV s _ _ _ h0T hT,le_trans BF HV s _ _ _ h1T hT,le_trans BF HV s _ _ _ hlT hT,
    le_trans BF HV s _ _ _ hA h3,le_trans BF HV s _ _ _ hd0 h2,le_trans BF HV s _ _ _ hd1 h2⟩

theorem literal_bound (B x p : M.Num) (hx : M.le x B) (hp : M.le p B) :
    M.le (literalKey M x p) (railLimit M B) :=
  pairM_mono BF HV s _ _ _ _ hx hp

theorem extra_bound (B x p : M.Num) (hx : M.le x B) (hp : M.le p B) :
    M.le (extraKey M x p) (extraLimit M B) :=
  suc_le_suc BF _ _ (literal_bound BF HV s B x p hx hp)

theorem clause_bound (B extra : M.Num) (S : Selector M) (hS : SelectorBound M B S)
    (he : M.le extra (extraLimit M B)) :
    strict M (clauseKey M S extra) (fullWidth M B) :=
  (BF.B11 _ _).mp (pairM_mono BF HV s _ _ _ _ (selectorKey_bound BF HV s B S hS) he)

theorem extra_width (B : M.Num) : M.le (extraLimit M B) (fullWidth M B) :=
  le_suc BF _ _ (pairM_le_right BF HV s _ _)

theorem raw_width (B : M.Num) : M.le B (fullWidth M B) := by
  have h := pairM_le_left BF HV s B B
  exact le_trans BF HV s _ _ _ h (le_trans BF HV s _ _ _ (le_suc BF _ _ (le_refl BF _)) (extra_width BF HV s B))

theorem rail_width (B x p : M.Num) (hx : M.le x B) (hp : M.le p B) :
    strict M (literalKey M x p) (fullWidth M B) := by
  have h := literal_bound BF HV s B x p hx hp
  exact strict_le_trans BF HV s _ _ _ ((BF.B11 _ _).mp h) (extra_width BF HV s B)

omit BF HV s in
theorem field_extra (q n T y p extra : M.Num) (S : Selector M) (P : Plan M)
    (H : FieldPlan M q n T y p extra S P) : extra=M.zero ∨ extra=extraKey M y p := by
  rcases H with ⟨_,h⟩|⟨j,_,_,h⟩|⟨j,_,_,h⟩|⟨j,_,_,h⟩|
    ⟨j,_,k,_,_,h⟩|⟨j,_,k,_,_,h⟩|⟨j,_,_,h⟩|⟨j,_,_,h⟩
  · exact Or.inl h.1
  · exact Or.inl h.1
  · exact Or.inl h.1
  · exact Or.inl h.1
  · rcases h with ⟨_,h⟩|⟨_,h⟩
    · exact Or.inl h.1
    · exact Or.inr h
  · rcases h with ⟨_,h⟩|⟨_,h⟩
    · exact Or.inl h.1
    · exact Or.inr h
  · exact Or.inl h.1
  · rcases h with ⟨_,h⟩|⟨_,_,h⟩|⟨_,h⟩
    · exact Or.inr h
    · exact Or.inl h.1
    · exact Or.inl h.1

/-- Once raw physical coordinates are bounded by B, an explicit single
    fixed-polynomial pairing width covers every selector, optional read,
    clause and signed literal in the actual native DNF. -/
theorem full_width_bound (B q n T z y p : M.Num) (F : M.Str) (C : Code)
    (hq : M.le (suc M q) B) (hn : M.le (suc M n) B) (hT : M.le T B) (h3 : M.le (nv M 3) B)
    (hy : M.le y B) (hp : M.le p M.one)
    (reqBound : ∀ S,StaticSelected M q n T z F S→∀ x b,Req M q n T S x b→M.le x B) :
    ∀ S,StaticSelected M q n T z F S→SelectorBound M B S ∧
      (∀ x p,M.le p M.one→Req M q n T S x (p=M.zero)→
        M.le x (fullWidth M B) ∧ strict M (literalKey M x p) (fullWidth M B)) ∧
      (∀ P extra,PlanFor M C n S P→FieldPlan M q n T y p extra S P→
        M.le extra (fullWidth M B) ∧ strict M (clauseKey M S extra) (fullWidth M B)) := by
  have hOne : M.le M.one B := by rw [← nv_one BF HV s]; exact le_trans BF HV s _ _ _ (nv_le BF 1 3 (by decide)) h3
  intro S hs
  have hS := static_descriptor_bound BF HV s B q n T z F S hq hn hT h3 hs
  refine ⟨hS,?_,?_⟩
  · intro x k hk hReq
    have hx := reqBound S hs x _ hReq
    exact ⟨le_trans BF HV s _ _ _ hx (raw_width BF HV s B),
      rail_width BF HV s B x k hx (le_trans BF HV s _ _ _ hk hOne)⟩
  · intro P extra hP hF
    have he : M.le extra (extraLimit M B) := by
      rcases field_extra q n T y p extra S P hF with rfl|rfl
      · exact BF.B9 _
      · exact extra_bound BF HV s B y p hy (le_trans BF HV s _ _ _ hp hOne)
    exact ⟨le_trans BF HV s _ _ _ he (extra_width BF HV s B),clause_bound BF HV s B extra S hS he⟩

end ATGPaperIIINativeWidth
#print axioms ATGPaperIIINativeWidth.selectorKey_bound
#print axioms ATGPaperIIINativeWidth.static_descriptor_bound
#print axioms ATGPaperIIINativeWidth.literal_bound
#print axioms ATGPaperIIINativeWidth.extra_bound
#print axioms ATGPaperIIINativeWidth.clause_bound
#print axioms ATGPaperIIINativeWidth.extra_width
#print axioms ATGPaperIIINativeWidth.raw_width
#print axioms ATGPaperIIINativeWidth.rail_width
#print axioms ATGPaperIIINativeWidth.field_extra
#print axioms ATGPaperIIINativeWidth.full_width_bound
