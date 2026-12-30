import PaperIIAliasSubstitution2426

/-! Rule-by-rule transport of actual finite first-order derivations
over realized aliases, allowing the original archived PV axioms under
translation. Arbitrary new logical axioms are not assumed. -/
namespace ATG.PaperII.AliasDerives2426
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVFormation
open ATG.PaperII.RealizedOpen2418 ATG.PaperII.SemanticNames2426
open ATG.PaperII.AliasSubstitution2426
noncomputable section

inductive ADerives (L : AliasLanguage) : {n : Nat} → List (AForm L n) → AForm L n → Prop where
  | hyp {n} {Γ : List (AForm L n)} {p} : p ∈ Γ → ADerives L Γ p
  | ax {n} {Γ : List (AForm L n)} {p} : Ax (translateForm L p) → ADerives L Γ p
  | weak {n} {Γ Δ : List (AForm L n)} {p} :
      (∀ q ∈ Γ, q ∈ Δ) → ADerives L Γ p → ADerives L Δ p
  | sub {n m} {Γ : List (AForm L n)} {p} (s : ASub L n m) :
      ADerives L Γ p → ADerives L (Γ.map (fun q => aSubst L q s)) (aSubst L p s)
  | falseE {n} {Γ : List (AForm L n)} {p} : ADerives L Γ .falsum → ADerives L Γ p
  | impI {n} {Γ : List (AForm L n)} {p q} :
      ADerives L (p::Γ) q → ADerives L Γ (.imp p q)
  | impE {n} {Γ : List (AForm L n)} {p q} :
      ADerives L Γ (.imp p q) → ADerives L Γ p → ADerives L Γ q
  | andI {n} {Γ : List (AForm L n)} {p q} :
      ADerives L Γ p → ADerives L Γ q → ADerives L Γ (.and p q)
  | andL {n} {Γ : List (AForm L n)} {p q} :
      ADerives L Γ (.and p q) → ADerives L Γ p
  | andR {n} {Γ : List (AForm L n)} {p q} :
      ADerives L Γ (.and p q) → ADerives L Γ q
  | orL {n} {Γ : List (AForm L n)} {p q} :
      ADerives L Γ p → ADerives L Γ (.or p q)
  | orR {n} {Γ : List (AForm L n)} {p q} :
      ADerives L Γ q → ADerives L Γ (.or p q)
  | orE {n} {Γ : List (AForm L n)} {p q r} :
      ADerives L Γ (.or p q) → ADerives L (p::Γ) r →
      ADerives L (q::Γ) r → ADerives L Γ r
  | notI {n} {Γ : List (AForm L n)} {p} :
      ADerives L (p::Γ) .falsum → ADerives L Γ (.not p)
  | notE {n} {Γ : List (AForm L n)} {p} :
      ADerives L Γ (.not p) → ADerives L Γ p → ADerives L Γ .falsum
  | dne {n} {Γ : List (AForm L n)} {p} :
      ADerives L Γ (.not (.not p)) → ADerives L Γ p
  | allI {n} {Γ : List (AForm L n)} {p : AForm L (n+1)} :
      ADerives L (Γ.map (aUp L)) p → ADerives L Γ (.all p)
  | allE {n} {Γ : List (AForm L n)} {p : AForm L (n+1)} (t : ATerm L n) :
      ADerives L Γ (.all p) → ADerives L Γ (aInstance L p t)
  | exI {n} {Γ : List (AForm L n)} {p : AForm L (n+1)} (t : ATerm L n) :
      ADerives L Γ (aInstance L p t) → ADerives L Γ (.some p)
  | exE {n} {Γ : List (AForm L n)} {p : AForm L (n+1)} {q : AForm L n} :
      ADerives L Γ (.some p) → ADerives L (p::Γ.map (aUp L)) (aUp L q) →
      ADerives L Γ q
  | eqRefl {n} {Γ : List (AForm L n)} (a : ATerm L n) :
      ADerives L Γ (.eq a a)
  | eqReplace {n} {Γ : List (AForm L n)} (p : AForm L (n+1)) (a b : ATerm L n) :
      ADerives L Γ (.eq a b) → ADerives L Γ (aInstance L p a) →
      ADerives L Γ (aInstance L p b)

theorem context_up_translate (L : AliasLanguage) {n : Nat} (Γ : List (AForm L n)) :
    (Γ.map (aUp L)).map (translateForm L) = (Γ.map (translateForm L)).map up := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih => simp only [List.map_cons,up_translate,ih]

theorem context_sub_translate (L : AliasLanguage) {n m : Nat} (Γ : List (AForm L n))
    (s : ASub L n m) :
    (Γ.map (fun q => aSubst L q s)).map (translateForm L) =
    (Γ.map (translateForm L)).map (subst (translateSub L s)) := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih => simp only [List.map_cons,subst_translate,ih]

theorem derives_translate (L : AliasLanguage) {n : Nat} {Γ : List (AForm L n)}
    {p : AForm L n} (d : ADerives L Γ p) :
    Derives (Γ.map (translateForm L)) (translateForm L p) := by
  induction d with
  | hyp h => exact .hyp (List.mem_map_of_mem h)
  | ax h => exact .ax h
  | weak h _ ih =>
    apply Derives.weak _ ih
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact List.mem_map_of_mem (h p hp)
  | sub s _ ih => rw [context_sub_translate,subst_translate]; exact .sub _ ih
  | falseE _ ih => exact .falseE ih
  | impI _ ih => exact .impI ih
  | impE _ _ ih ih' => exact .impE ih ih'
  | andI _ _ ih ih' => exact .andI ih ih'
  | andL _ ih => exact .andL ih
  | andR _ ih => exact .andR ih
  | orL _ ih => exact .orL ih
  | orR _ ih => exact .orR ih
  | orE _ _ _ ih ih' ih'' => exact .orE ih ih' ih''
  | notI _ ih => exact .notI ih
  | notE _ _ ih ih' => exact .notE ih ih'
  | dne _ ih => exact .dne ih
  | allI _ ih => rw [context_up_translate] at ih; exact .allI ih
  | allE t _ ih => rw [instance_translate]; exact .allE _ ih
  | exI t _ ih => rw [instance_translate] at ih; exact .exI _ ih
  | exE _ _ ih ih' =>
    simp only [List.map_cons,context_up_translate,up_translate] at ih'
    exact .exE ih ih'
  | eqRefl a => exact .eqRefl _
  | eqReplace p a b _ _ ih ih' =>
    rw [instance_translate] at ih' ⊢
    exact .eqReplace _ _ _ ih ih'

#print axioms context_up_translate
#print axioms context_sub_translate
#print axioms derives_translate
end
end ATG.PaperII.AliasDerives2426
