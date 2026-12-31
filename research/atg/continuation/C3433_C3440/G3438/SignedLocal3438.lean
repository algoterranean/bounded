import Std
namespace G3438
/-- Literal terminal relation T has no clock or computational cap.
The common cap bounds only existential receipt records. -/
theorem unclocked_game {W Z : Type} (V:W→Prop) (T:Bool→Z→Prop)
    (h:(∃z,T true z) ∧ (∃w,V w) ∨ (∃z,T false z) ∧ ¬∃w,V w) :
    ∀w,∃b z y,T b z ∧ (if b then V y else ¬V w) := by
  classical
  intro w
  rcases h with ⟨⟨z,hz⟩,⟨y,hy⟩⟩|⟨⟨z,hz⟩,hn⟩
  · exact ⟨true,z,y,hz,hy⟩
  · exact ⟨false,z,w,hz,fun hw=>hn ⟨w,hw⟩⟩

theorem sign_bounds {W Z : Type} (V:W→Prop) (T:Bool→Z→Prop)
    (B:Z→Prop) (dummy:W)
    (hu:∀b b' z z',T b z→T b' z'→b=b')
    (h:∀w,∃b z y,B z ∧ T b z ∧ (if b then V y else ¬V w)) :
    ((∃z,B z ∧ T true z) ↔ ∃w,V w) ∧
    ((∃z,B z ∧ T false z) ↔ ¬∃w,V w) := by
  constructor
  · constructor
    · rintro ⟨z,hb,ht⟩
      obtain ⟨b,z',y,_,ht',hy⟩:=h dummy
      have e:=hu b true z' z ht' ht
      subst b
      exact ⟨y,hy⟩
    · rintro ⟨w,hw⟩
      obtain ⟨b,z,y,hb,ht,hy⟩:=h w
      cases b
      · exact False.elim (hy hw)
      · exact ⟨z,hb,ht⟩
  · constructor
    · rintro ⟨z,hb,ht⟩ ⟨w,hw⟩
      obtain ⟨b,z',y,_,ht',hy⟩:=h w
      have e:=hu b false z' z ht' ht
      subst b
      exact hy hw
    · intro hn
      obtain ⟨b,z,y,hb,ht,hy⟩:=h dummy
      cases b
      · exact ⟨z,hb,ht⟩
      · exact False.elim (hn ⟨y,hy⟩)

/-- For complete box-local Sigma1 classifiers, only PIND is needed:
one guards the classifier outside its exact local truth domain. -/
theorem local_pind {N : Type} [LE N] (zero a:N) (half:N→N)
    (Phi P:N→Prop) (ha:a≤a) (hz:zero≤a)
    (hh:∀x,x≤a→half x≤a)
    (hlocal:∀x,x≤a→(P x↔Phi x))
    (hind:(zero≤a→P zero)→
      (∀x,(half x≤a→P (half x))→(x≤a→P x))→∀x,x≤a→P x)
    (h0:Phi zero) (hs:∀x,Phi (half x)→Phi x) : Phi a := by
  apply (hlocal a ha).mp
  apply hind
  · intro _
    exact (hlocal zero hz).mpr h0
  · intro x ih hxa
    exact (hlocal x hxa).mpr (hs x ((hlocal _ (hh x hxa)).mp (ih (hh x hxa))))
  · exact ha

#print axioms unclocked_game
#print axioms sign_bounds
#print axioms local_pind
end G3438
