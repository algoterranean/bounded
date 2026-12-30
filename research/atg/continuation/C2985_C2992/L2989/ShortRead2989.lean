import FiniteFormula2981
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.NativeFormula
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P


-- All accessed bit positions are within the supplied physical range.
-- Implication guards are respected: if standard antecedent is false,
-- its consequent need not be evaluated (so j<=b with j<b guard safe).
def shortSafe2989 (allow:Nat→Nat→Prop) (n:NEnv listModel)(s:SEnv listModel):Formula→Prop
  | .falsum|.truth|.eq _ _|.le _ _|.strEq _ _=>True
  | .bit a j=>allow j (evalTerm listModel n s a)
  | .not p=>shortSafe2989 allow n s p
  | .and p q=>shortSafe2989 allow n s p∧(Eval listModel n s p → shortSafe2989 allow n s q)
  | .or p q=>shortSafe2989 allow n s p∧(¬Eval listModel n s p → shortSafe2989 allow n s q)
  | .implies p q=>shortSafe2989 allow n s p∧(Eval listModel n s p → shortSafe2989 allow n s q)
  | .allLE t p|.someLE t p=>∀k:Nat,k≤evalTerm listModel n s t → shortSafe2989 allow (ATG.TwoSorted.push k n) s p

include P in
theorem evalFiniteShort2989(ok:Nat→Prop)(word:Nat→List Bool)(s:SEnv M)
    (hlen:∀i,ok i→(M).length (s i)=num M (word i).length)
    (allow:Nat→Nat→Prop)
    (hbit:∀i j,allow i j → ((M).bit (num M j) (s i)↔(word i).getD j false=true))
    (n:NEnv listModel)(f:Formula)(hf:formulaAllowed2981 ok f)
    (hsafe:shortSafe2989 allow n word f):
    Eval M (fun i=>num M (n i)) s f ↔Eval listModel n word f:=by
  induction f generalizing n with
  | falsum=>rfl
  | truth=>rfl
  | strEq i j=>exact False.elim hf
  | eq a b=>
    change (evalTerm M (fun i=>num M (n i)) s a=evalTerm M (fun i=>num M (n i)) s b)↔_
    rw [termFinite2981 A P ok word s hlen n a hf.1,termFinite2981 A P ok word s hlen n b hf.2]
    exact ⟨fun h=>numInj2981 A P h,fun h=>congrArg (num M) h⟩
  | le a b=>
    change leP A (evalTerm M (fun i=>num M (n i)) s a) (evalTerm M (fun i=>num M (n i)) s b)↔_
    rw [termFinite2981 A P ok word s hlen n a hf.1,termFinite2981 A P ok word s hlen n b hf.2]
    exact numLe2981 A P _ _
  | bit a j=>
    change ((M).bit (evalTerm M (fun i=>num M (n i)) s a) (s j))↔_
    rw [termFinite2981 A P ok word s hlen n a hf]
    exact hbit j _ hsafe
  | not f ih=>exact not_congr (ih n hf hsafe)
  | and f g ih1 ih2=>
    have he:=ih1 n hf.1 hsafe.1
    constructor
    · rintro ⟨ha,hb⟩
      have h':=he.mp ha
      exact ⟨h',(ih2 n hf.2 (hsafe.2 h')).mp hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨he.mpr ha,(ih2 n hf.2 (hsafe.2 ha)).mpr hb⟩
  | or f g ih1 ih2=>
    have he:=ih1 n hf.1 hsafe.1
    by_cases hp:Eval listModel n word f
    · exact ⟨fun _=>Or.inl hp,fun _=>Or.inl (he.mpr hp)⟩
    · exact ⟨fun h=>h.elim (fun h'=>False.elim (hp (he.mp h'))) (fun h'=>Or.inr ((ih2 n hf.2 (hsafe.2 hp)).mp h')),
        fun h=>h.elim (fun h'=>False.elim (hp h')) (fun h'=>Or.inr ((ih2 n hf.2 (hsafe.2 hp)).mpr h'))⟩
  | implies f g ih1 ih2=>
    have he:=ih1 n hf.1 hsafe.1
    constructor
    · intro h ha
      exact (ih2 n hf.2 (hsafe.2 ha)).mp (h (he.mpr ha))
    · intro h ha
      have ha':=he.mp ha
      exact (ih2 n hf.2 (hsafe.2 ha')).mpr (h ha')
  | allLE t f ih=>
    change (∀x,leP A x (evalTerm M (fun i=>num M (n i)) s t)→
      Eval M (ATG.TwoSorted.push x (fun i=>num M (n i))) s f)↔_
    rw [termFinite2981 A P ok word s hlen n t hf.1]
    have hs(k:Nat):ATG.TwoSorted.push (num M k) (fun i=>num M (n i))=
      (fun i=>num M (ATG.TwoSorted.push k n i)):=by funext i;cases i <;> rfl
    constructor
    · intro h k hk
      have h':=h (num M k) ((numLe2981 A P _ _).mpr hk)
      rw [hs] at h'
      exact (ih (ATG.TwoSorted.push k n) hf.2 (hsafe k hk)).mp h'
    · intro h x hx
      obtain ⟨k,hk,he⟩:=finiteIndex2973 A P _ _ hx
      rw [he,hs]
      exact (ih (ATG.TwoSorted.push k n) hf.2 (hsafe k hk)).mpr (h k hk)
  | someLE t f ih=>
    change (∃x,leP A x (evalTerm M (fun i=>num M (n i)) s t)∧
      Eval M (ATG.TwoSorted.push x (fun i=>num M (n i))) s f)↔_
    rw [termFinite2981 A P ok word s hlen n t hf.1]
    have hs(k:Nat):ATG.TwoSorted.push (num M k) (fun i=>num M (n i))=
      (fun i=>num M (ATG.TwoSorted.push k n i)):=by funext i;cases i <;> rfl
    constructor
    · rintro ⟨x,hx,hh⟩
      obtain ⟨k,hk,he⟩:=finiteIndex2973 A P _ _ hx
      rw [he,hs] at hh
      exact ⟨k,hk,(ih (ATG.TwoSorted.push k n) hf.2 (hsafe k hk)).mp hh⟩
    · rintro ⟨k,hk,hh⟩
      refine ⟨num M k,(numLe2981 A P _ _).mpr hk,?_⟩
      rw [hs]
      exact (ih (ATG.TwoSorted.push k n) hf.2 (hsafe k hk)).mpr hh

#print axioms evalFiniteShort2989
end ATG.PAResearch.L2781
