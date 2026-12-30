import MinReceipt2627

namespace MaxMask2635
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVProof ATG.BinaryPVBoundedInduction ATG.BinaryPVGrammarIndependence
open ATG.BinaryPVCut MinReceipt2627
noncomputable section

def accepted (M : Structure) (ok : Code 2) (roster w : M.Carrier) : Prop :=
  M.func ok ![roster,w] = oneM M
def count (M : Structure) (cnt : Code 1) (w : M.Carrier) : M.Carrier :=
  M.func cnt (fun _=>w)

/-- Exact free variables [x, roster, cap]. The witness is a bounded
packed subset of YES receipts; not a full signed proof collection. -/
def maxFormula (ok : Code 2) (cnt : Code 1) : BForm 3 :=
  .someLE (.var 2) (.openF
    (.and (.eq (.app ok ![.var 2,.var 0]) one)
      (.le (len (.var 1)) (.app cnt (fun _=>.var 0)))))

def Good (M : Structure) (ok : Code 2) (cnt : Code 1)
    (roster cap x : M.Carrier) : Prop :=
  ∃ w, M.le w cap ∧ accepted M ok roster w ∧
    M.le (lengthM M x) (count M cnt w)

theorem max_sem (M : Structure) (ok : Code 2) (cnt : Code 1)
    (roster cap x : M.Carrier) :
    Holds M (extend x ![roster,cap]) (bEmbed (maxFormula ok cnt)) ↔
      Good M ok cnt roster cap x := by
  rw [maxFormula,some_sem]
  unfold Good accepted count lengthM oneM zeroM
  simp only [bEmbed,embedOpen,Holds,value]
  apply exists_congr
  intro y
  let ρ := extend y (extend x ![roster,cap])
  have hbound : extend x ![roster,cap] 2 = cap := rfl
  have hargs : (fun i : Fin 2 => value M ((![.var 2,.var 0] : Fin 2 → Term 4) i) ρ) =
      ![roster,y] := by
    funext i
    fin_cases i <;> rfl
  rw [hbound]
  change (M.le y cap ∧ (M.func ok _ = value M one ρ) ∧
    M.le (value M (len (.var 1)) ρ) (M.func cnt (fun _=>value M (.var 0) ρ))) ↔ _
  rw [hargs,one_value]
  rfl

theorem actual_max_boundary (M : Structure) (ok : Code 2) (cnt : Code 1)
    (roster cap t : M.Carrier)
    (hPIND : Holds M ![roster,cap] (Pind (maxFormula ok cnt)))
    (hb : Good M ok cnt roster cap (zeroM M))
    (he : ¬ Good M ok cnt roster cap t) :
    ∃ x, Good M ok cnt roster cap (halfM M x) ∧
      ¬ Good M ok cnt roster cap x := by
  classical
  have h := (pind_sem M (maxFormula ok cnt) ![roster,cap]).mp hPIND
  by_contra hn
  have hb' := (max_sem M ok cnt roster cap _).mpr hb
  have hs : ∀ x, Holds M (extend (halfM M x) ![roster,cap]) (bEmbed (maxFormula ok cnt)) →
      Holds M (extend x ![roster,cap]) (bEmbed (maxFormula ok cnt)) := by
    intro x hx
    apply (max_sem M ok cnt roster cap x).mpr
    by_contra hbad
    exact hn ⟨x,(max_sem M ok cnt roster cap _).mp hx,hbad⟩
  exact he ((max_sem M ok cnt roster cap t).mp (h hb' hs t))

/-- Standard open length law: if a lies between consecutive half/full
lengths, every strictly greater b reaches the next threshold. -/
def MaxLaw (M : Structure) : Prop :=
  ∀ x a b, M.le (lengthM M (halfM M x)) a →
    ¬ M.le (lengthM M x) a →
    LT M a b → M.le (lengthM M x) b

theorem standard_max_law : MaxLaw standardStructure := by
  intro x a b h h' hb
  change Nat at x a b
  change (msp x 1).size≤a at h
  change ¬ x.size≤a at h'
  change a≤b ∧ a≠b at hb
  change x.size≤b
  by_cases hx:x=0
  · subst x
    exact False.elim (h' h)
  · have hs := size_half x hx
    omega

theorem max_pack_from_boundary (M : Structure) (ok : Code 2) (cnt : Code 1)
    (roster cap : M.Carrier) (law : MaxLaw M)
    (h : ∃ x,Good M ok cnt roster cap (halfM M x) ∧
      ¬ Good M ok cnt roster cap x) :
    ∃ w,M.le w cap ∧ accepted M ok roster w ∧
      ∀ v,M.le v cap → accepted M ok roster v →
        ¬ LT M (count M cnt w) (count M cnt v) := by
  obtain ⟨x,⟨w,hw,ha,hc⟩,hn⟩:=h
  have hx : ¬ M.le (lengthM M x) (count M cnt w) := by
    intro hc'
    exact hn ⟨w,hw,ha,hc'⟩
  refine ⟨w,hw,ha,?_⟩
  intro v hv hv' hlt
  exact hn ⟨v,hv,hv',law x _ _ hc hx hlt⟩

theorem actual_maximal_pack (M : Structure) (ok : Code 2) (cnt : Code 1)
    (roster cap t : M.Carrier) (law : MaxLaw M)
    (hPIND : Holds M ![roster,cap] (Pind (maxFormula ok cnt)))
    (hb : Good M ok cnt roster cap (zeroM M))
    (he : ¬ Good M ok cnt roster cap t) :
    ∃ w,M.le w cap ∧ accepted M ok roster w ∧
      ∀ v,M.le v cap → accepted M ok roster v →
        ¬ LT M (count M cnt w) (count M cnt v) :=
  max_pack_from_boundary M ok cnt roster cap law
    (actual_max_boundary M ok cnt roster cap t hPIND hb he)

#print axioms max_sem
#print axioms actual_max_boundary
#print axioms standard_max_law
#print axioms max_pack_from_boundary
#print axioms actual_maximal_pack
end
end MaxMask2635
