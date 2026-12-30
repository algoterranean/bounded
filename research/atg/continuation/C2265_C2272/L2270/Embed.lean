import Std
namespace L2270

-- Abstract finite atomic/negated-atomic diagram compatibility:
-- its existential failure in the standard model is universal-open.
theorem finite_diagram_compatible {StdM Small : Type}
    (stdDiag : StdM→Prop) (smallDiag : Small→Prop)
    (universalTransfer : (∀ s,¬stdDiag s) → ∀ a,¬smallDiag a)
    (a : Small) (ha : smallDiag a) : ∃ s,stdDiag s := by
  classical
  by_cases h : ∃ s,stdDiag s
  · exact h
  · exact False.elim (universalTransfer (fun s hs=>h ⟨s,hs⟩) a ha)

-- Any true universally sound refuter cannot coexist in the small
-- substructure with an ambient witness, even if proof length unbounded.
theorem no_sound_refuter {S M : Type} (embed : S→M)
    (CertS : S→S→Prop) (CertM ValM : M→M→Prop)
    (preserve : ∀ f p,CertS f p→CertM (embed f) (embed p))
    (sound : ∀ f p w,CertM f p→ValM f w→False)
    (f : S) (ambient : ∃ w,ValM (embed f) w) : ∀ p,¬CertS f p := by
  intro p hp
  obtain ⟨w,hw⟩:=ambient
  exact sound (embed f) (embed p) w (preserve f p hp) hw

-- An initial/length-closed embedding would reflect bounded witnesses,
-- contrary to genuine omission.
theorem no_bounded_initial_embedding {S M : Type} (embed : S→M)
    (B : M→M→Prop) (ValS : S→S→Prop) (ValM : M→M→Prop)
    (reflect : ∀ x w,ValM (embed x) (embed w)→ValS x w)
    (initial : ∀ t w,B w (embed t)→∃ v,embed v=w)
    (x t : S) (smallFail : ∀ w,¬ValS x w)
    (ambient : ∃ w,B w (embed t) ∧ ValM (embed x) w) : False := by
  obtain ⟨w,hb,hv⟩:=ambient
  obtain ⟨v,he⟩:=initial t w hb
  apply smallFail v
  apply reflect x v
  rw [he]; exact hv

-- Real raw resolution local semantics. Literal (x,b) true iff
-- assignment x=b; selected opposite pivot literals are removed.
def Sat (w : Nat→Bool) (C : Nat→Bool→Prop) : Prop :=
  ∃ x b,C x b ∧ w x=b
def resolvent (p : Nat) (L R : Nat→Bool→Prop) (x : Nat) (b : Bool) : Prop :=
  (L x b ∧ (x,b)≠(p,true)) ∨ (R x b ∧ (x,b)≠(p,false))

theorem resolution_preserves (w : Nat→Bool) (p : Nat) (L R : Nat→Bool→Prop)
    (hL : Sat w L) (hR : Sat w R) : Sat w (resolvent p L R) := by
  obtain ⟨x,b,hx,hv⟩:=hL
  obtain ⟨y,c,hy,hw⟩:=hR
  by_cases hl : (x,b)=(p,true)
  · by_cases hr : (y,c)=(p,false)
    · have h1 : w p=true := by
        have hx0 := congrArg Prod.fst hl
        have hb := congrArg Prod.snd hl
        simp at hx0 hb
        simpa [hx0,hb] using hv
      have h2 : w p=false := by
        have hy0 := congrArg Prod.fst hr
        have hc := congrArg Prod.snd hr
        simp at hy0 hc
        simpa [hy0,hc] using hw
      rw [h1] at h2
      contradiction
    · exact ⟨y,c,Or.inr ⟨hy,hr⟩,hw⟩
  · exact ⟨x,b,Or.inl ⟨hx,hl⟩,hv⟩

theorem no_empty_clause (w : Nat→Bool) : ¬Sat w (fun _ _=>False) := by
  rintro ⟨_,_,h,_⟩; exact h

-- The bank is internally negative but no standard sound proof checker
-- has a represented certificate there; this refutes completeness.
theorem internal_completeness_fails {S : Type} (Val Cert : S→S→Prop)
    (f : S) (noval : ∀ w,¬Val f w) (nocert : ∀ p,¬Cert f p) :
    ¬(∀ x,(∀ w,¬Val x w)→∃ p,Cert x p) := by
  intro h
  obtain ⟨p,hp⟩:=h f noval
  exact nocert p hp

theorem standard_and_countermodel {Prov NegProv : Prop}
    (std : Prop) (small : Prop) (stdTrue : std) (smallFalse : ¬small)
    (soundP : Prov→small) (soundN : NegProv→¬std) :
    ¬Prov ∧ ¬NegProv :=
  ⟨fun h=>smallFalse (soundP h),fun h=>(soundN h) stdTrue⟩

#print axioms finite_diagram_compatible
#print axioms no_sound_refuter
#print axioms no_bounded_initial_embedding
#print axioms resolution_preserves
#print axioms no_empty_clause
#print axioms internal_completeness_fails
#print axioms standard_and_countermodel
end L2270
