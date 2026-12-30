namespace D2106
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction ATG.PaperII.BinaryPrintedAxioms1072
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098
noncomputable section
set_option maxHeartbeats 4000000

-- No semantic assumption: every extra primitive base open syntax has a
-- literal archived printed base-language sharply bounded formula.
theorem baseTerm_L {n : Nat} {t : Term n} (h : BaseTerm t) : ∃ u : LTerm n, lTerm u=t := by
  induction h with
  | var j => exact ⟨.var j,by simp only [lTerm]⟩
  | zero a =>
    refine ⟨.zero,?_⟩
    simp only [lTerm]
    change Term.app .zero _ = Term.app .zero _
    congr 1; funext j; exact Fin.elim0 j
  | succ a _ ih =>
    obtain ⟨u,hu⟩ := ih 0
    refine ⟨.succ u,?_⟩
    simp only [lTerm]
    change Term.app .succ _ = Term.app .succ _
    congr 1; funext j; have he : j=0 := Subsingleton.elim j 0; subst j; exact hu
  | add a _ ih =>
    obtain ⟨u,hu⟩ := ih 0
    obtain ⟨v,hv⟩ := ih 1
    refine ⟨.add u v,?_⟩
    simp only [lTerm]
    change Term.app .add _ = Term.app .add _
    congr 1; funext j; cases j using Fin.cases
    · exact hu
    · have he : ‹Fin 1›=0 := Subsingleton.elim _ 0; subst_vars; exact hv
  | mul a _ ih =>
    obtain ⟨u,hu⟩ := ih 0
    obtain ⟨v,hv⟩ := ih 1
    refine ⟨.mul u v,?_⟩
    simp only [lTerm]
    change Term.app .mul _ = Term.app .mul _
    congr 1; funext j; cases j using Fin.cases
    · exact hu
    · have he : ‹Fin 1›=0 := Subsingleton.elim _ 0; subst_vars; exact hv
  | len a _ ih =>
    obtain ⟨u,hu⟩ := ih 0
    refine ⟨.len u,?_⟩
    simp only [lTerm]
    change Term.app .len _ = Term.app .len _
    congr 1; funext j; have he : j=0 := Subsingleton.elim j 0; subst j; exact hu
  | msp a _ ih =>
    obtain ⟨u,hu⟩ := ih 0
    obtain ⟨v,hv⟩ := ih 1
    refine ⟨.msp u v,?_⟩
    simp only [lTerm]
    change Term.app .msp _ = Term.app .msp _
    congr 1; funext j; cases j using Fin.cases
    · exact hu
    · have he : ‹Fin 1›=0 := Subsingleton.elim _ 0; subst_vars; exact hv
  | smash a _ ih =>
    obtain ⟨u,hu⟩ := ih 0
    obtain ⟨v,hv⟩ := ih 1
    refine ⟨.smash u v,?_⟩
    simp only [lTerm]
    change Term.app .smash _ = Term.app .smash _
    congr 1; funext j; cases j using Fin.cases
    · exact hu
    · have he : ‹Fin 1›=0 := Subsingleton.elim _ 0; subst_vars; exact hv

theorem baseOpen_LSharp {n : Nat} {p : OpenFormula n} (h : BaseOpen p) :
    ∃ q : LSharp n, bEmbed (lSharp q)=embedOpen p := by
  induction h with
  | falsum => exact ⟨.falsum,rfl⟩
  | eq ha hb =>
    obtain ⟨a,ha'⟩ := baseTerm_L ha
    obtain ⟨b,hb'⟩ := baseTerm_L hb
    exact ⟨.eq a b,by simp only [lSharp,bEmbed,embedOpen,ha',hb']⟩
  | le ha hb =>
    obtain ⟨a,ha'⟩ := baseTerm_L ha
    obtain ⟨b,hb'⟩ := baseTerm_L hb
    exact ⟨.le a b,by simp only [lSharp,bEmbed,embedOpen,ha',hb']⟩
  | not ha ih =>
    obtain ⟨a,ha'⟩ := ih
    exact ⟨.not a,by simp only [lSharp,bEmbed,embedOpen,ha']⟩
  | and ha hb iha ihb =>
    obtain ⟨a,ha'⟩ := iha
    obtain ⟨b,hb'⟩ := ihb
    exact ⟨.and a b,by simp only [lSharp,bEmbed,embedOpen,ha',hb']⟩
  | or ha hb iha ihb =>
    obtain ⟨a,ha'⟩ := iha
    obtain ⟨b,hb'⟩ := ihb
    exact ⟨.or a b,by simp only [lSharp,bEmbed,embedOpen,ha',hb']⟩
  | imp ha hb iha ihb =>
    obtain ⟨a,ha'⟩ := iha
    obtain ⟨b,hb'⟩ := ihb
    exact ⟨.imp a b,by simp only [lSharp,bEmbed,embedOpen,ha',hb']⟩

theorem extended_IND_is_printed {n : Nat} (p : OpenFormula (n+1)) (h : BaseOpen p) :
    PrintedAx (closeAll (sind p)) := by
  obtain ⟨q,hq⟩ := baseOpen_LSharp h
  have he : ordinaryIND (lSharp q) = sind p := by
    unfold ordinaryIND ordinaryParent sind sindStep pindBase
    rw [hq]
  rw [←he]; exact PrintedAx.ordinary q

-- Exact syntactic composition lemmas used for closed axioms under
-- arbitrary object substitutions and quantifier introduction/elimination.
theorem subst_term_comp {n m k : Nat} (s : Sub n m) (t : Sub m k) :
    (a : Term n) → substTerm t (substTerm s a) = substTerm (fun j=>substTerm t (s j)) a
  | .var j => rfl
  | .app f ts => by
    change Term.app f _ = Term.app f _
    congr 1; funext j; exact subst_term_comp s t (ts j)

theorem subst_term_rename {n m k : Nat} (r : Fin n→Fin m) (s : Sub m k) :
    (a : Term n) → substTerm s (renameTerm r a) = substTerm (fun j=>s (r j)) a
  | .var _ => rfl
  | .app f ts => by
    change Term.app f _ = Term.app f _
    congr 1; funext j; exact subst_term_rename r s (ts j)

theorem rename_subst_term {n m k : Nat} (r : Fin m→Fin k) (s : Sub n m) :
    (a : Term n) → renameTerm r (substTerm s a) = substTerm (fun j=>renameTerm r (s j)) a
  | .var _ => rfl
  | .app f ts => by
    change Term.app f _ = Term.app f _
    congr 1; funext j; exact rename_subst_term r s (ts j)

theorem lift_subst_weaken {n m : Nat} (s : Sub n m) (a : Term n) :
    substTerm (liftSub s) (weaken a) = weaken (substTerm s a) := by
  unfold weaken
  rw [subst_term_rename,rename_subst_term]
  rfl

theorem lift_comp {n m k : Nat} (s : Sub n m) (t : Sub m k) :
    (fun j=>substTerm (liftSub t) (liftSub s j)) =
      liftSub (fun j=>substTerm t (s j)) := by
  funext j; cases j using Fin.cases
  · rfl
  · exact lift_subst_weaken t (s _)

theorem subst_form_comp {n : Nat} (p : Form n) :
    ∀ {m k : Nat} (s : Sub n m) (t : Sub m k),
    subst t (subst s p) = subst (fun j=>substTerm t (s j)) p := by
  induction p with
  | falsum => intros; rfl
  | eq a b | le a b => intros; simp only [subst,subst_term_comp]
  | imp a b ha hb | and a b ha hb | or a b ha hb => intros; simp only [subst,ha,hb]
  | not a ha => intros; simp only [subst,ha]
  | all a ha | some a ha => intros; simp only [subst,ha,lift_comp]

theorem subst_term_id {n : Nat} :
    (a : Term n) → substTerm Term.var a = a
  | .var _ => rfl
  | .app f ts => by
    change Term.app f _ = Term.app f _
    congr 1; funext j; exact subst_term_id (ts j)

theorem lift_id (n : Nat) : liftSub (Term.var : Sub n n) = Term.var := by
  funext j; cases j using Fin.cases <;> rfl

theorem subst_form_id {n : Nat} (p : Form n) : subst Term.var p = p := by
  induction p with
  | falsum => rfl
  | eq a b | le a b => simp only [subst,subst_term_id]
  | imp a b ha hb | and a b ha hb | or a b ha hb => simp only [subst,ha,hb]
  | not a ha => simp only [subst,ha]
  | all a ha | some a ha => simp only [subst,lift_id,ha]

def raiseClosed (n : Nat) (p : Form 0) : Form n := subst (Fin.elim0 : Sub 0 n) p

theorem raise_subst {n m : Nat} (s : Sub n m) (p : Form 0) :
    subst s (raiseClosed n p) = raiseClosed m p := by
  unfold raiseClosed
  rw [subst_form_comp]
  congr 1
  funext j; exact Fin.elim0 j

theorem raise_zero (p : Form 0) : raiseClosed 0 p = p := by
  unfold raiseClosed
  have he : (Fin.elim0 : Sub 0 0) = Term.var := by funext j; exact Fin.elim0 j
  rw [he,subst_form_id]

-- Old syntax is restored by exact extraction from BinaryPVProof.lean.
abbrev OldDerives := @ATG.BinaryPVProof.Derives

-- The two extracted recursive substitutions are extensionally identical.
-- Separate namespaces do not justify definitional equality of arbitrary syntax.
theorem old_substTerm_eq {n m : Nat} (s : Sub n m) :
    (a : Term n) → ATG.BinaryPVProof.substTerm s a = substTerm s a
  | .var _ => rfl
  | .app f ts => by
    change Term.app f _ = Term.app f _
    congr 1; funext j; exact old_substTerm_eq s (ts j)

theorem old_subst_eq {n : Nat} (p : Form n) :
    ∀ {m : Nat} (s : Sub n m), ATG.BinaryPVProof.subst s p = subst s p := by
  induction p with
  | falsum => intros; rfl
  | eq a b | le a b => intros; simp only [ATG.BinaryPVProof.subst,subst,old_substTerm_eq]
  | imp a b ha hb | and a b ha hb | or a b ha hb => intros; simp only [ATG.BinaryPVProof.subst,subst,ha,hb]
  | not a ha => intros; simp only [ATG.BinaryPVProof.subst,subst,ha]
  | all a ha | some a ha =>
    intro m s
    simp only [ATG.BinaryPVProof.subst,subst,ha]
    rfl

theorem old_instance_eq {n : Nat} (p : Form (n+1)) (t : Term n) :
    ATG.BinaryPVProof.instanceOf p t = instanceOf p t := old_subst_eq p (plug t)
theorem old_up_eq {n : Nat} (p : Form n) : ATG.BinaryPVProof.up p = up p :=
  old_subst_eq p (shiftSub n)

theorem old_pind_eq {n : Nat} (p : OpenFormula (n+1)) : ATG.BinaryPVProof.pind p = pind p := by
  unfold ATG.BinaryPVProof.pind pind ATG.BinaryPVProof.pindBase pindBase ATG.BinaryPVProof.pindParent pindParent
  rw [old_instance_eq,old_subst_eq]

theorem closure_specialize {n : Nat} {Γ : List (Form n)} :
    ∀ {k : Nat} (p : Form k) (s : Sub k n),
    OldDerives Γ (raiseClosed n (closeAll p)) → OldDerives Γ (subst s p)
  | 0,p,s,h => by
    have he : s = (Fin.elim0 : Sub 0 n) := by funext j; exact Fin.elim0 j
    rw [he]; exact h
  | k+1,p,s,h => by
    let t : Sub k n := fun j=>s j.succ
    have ha : OldDerives Γ (.all (subst (liftSub t) p)) := closure_specialize (.all p) t h
    have he := ATG.BinaryPVProof.Derives.allE (s 0) ha
    rw [old_instance_eq] at he
    change OldDerives Γ (subst (plug (s 0)) (subst (liftSub t) p)) at he
    rw [subst_form_comp] at he
    have ht : (fun j=>substTerm (plug (s 0)) (liftSub t j))=s := by
      funext j; cases j using Fin.cases
      · rfl
      · exact subst_weaken_term (s 0) (s _)
    rw [ht] at he; exact he

theorem closure_open {n : Nat} {Γ : List (Form n)} (p : Form n)
    (h : OldDerives Γ (raiseClosed n (closeAll p))) : OldDerives Γ p := by
  have he := closure_specialize p Term.var h
  rw [subst_form_id] at he; exact he

def Raised (n : Nat) (Δ : List (Form 0)) : List (Form n) := Δ.map (raiseClosed n)
def PA (Δ : List (Form 0)) : Prop := ∀ q∈Δ, PrintedAx q
def CP {n : Nat} (Γ : List (Form n)) (p : Form n) : Prop :=
  ∃ Δ : List (Form 0), PA Δ ∧ OldDerives (Γ ++ Raised n Δ) p

theorem raised_sub {n m : Nat} (s : Sub n m) (Δ : List (Form 0)) :
    (Raised n Δ).map (ATG.BinaryPVProof.subst s) = Raised m Δ := by
  unfold Raised
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,old_subst_eq,raise_subst]

theorem raised_up {n : Nat} (Δ : List (Form 0)) :
    (Raised n Δ).map ATG.BinaryPVProof.up = Raised (n+1) Δ := by
  unfold Raised
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,old_up_eq,up,raise_subst]

theorem old_map_sub {n m : Nat} (s : Sub n m) (Γ : List (Form n)) :
    Γ.map (ATG.BinaryPVProof.subst s) = Γ.map (subst s) := by
  apply List.map_congr_left; intro p _; exact old_subst_eq p s

theorem old_map_up {n : Nat} (Γ : List (Form n)) :
    Γ.map ATG.BinaryPVProof.up = Γ.map up := by
  apply List.map_congr_left; intro p _; exact old_up_eq p

theorem pa_append {Δ Θ : List (Form 0)} (h : PA Δ) (k : PA Θ) : PA (Δ++Θ) := by
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact h p hp
  · exact k p hp

theorem lifted_weak {n : Nat} {Γ Λ : List (Form n)} {Δ Θ : List (Form 0)} {p : Form n}
    (h : ∀ q∈Γ,q∈Λ) (k : ∀ q∈Δ,q∈Θ)
    (hd : OldDerives (Γ ++ Raised n Δ) p) : OldDerives (Λ ++ Raised n Θ) p := by
  apply ATG.BinaryPVProof.Derives.weak _ hd
  intro q hq
  rcases List.mem_append.mp hq with hq|hq
  · exact List.mem_append.mpr (.inl (h q hq))
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨r,k r hr,rfl⟩))

theorem cp_old {n : Nat} {Γ : List (Form n)} {p : Form n} (h : OldDerives Γ p) : CP Γ p :=
  ⟨[],by simp [PA],by simpa only [Raised,List.map_nil,List.append_nil] using h⟩

theorem cp_unary {n : Nat} {Γ : List (Form n)} {p q : Form n}
    (f : ∀ Λ : List (Form n), OldDerives Λ p → OldDerives Λ q) (h : CP Γ p) : CP Γ q := by
  obtain ⟨Δ,hp,hd⟩ := h
  exact ⟨Δ,hp,f _ hd⟩

theorem cp_binary {n : Nat} {Γ : List (Form n)} {p q r : Form n}
    (f : ∀ Λ : List (Form n), OldDerives Λ p → OldDerives Λ q → OldDerives Λ r)
    (hp : CP Γ p) (hq : CP Γ q) : CP Γ r := by
  obtain ⟨Δ,hΔ,hp⟩ := hp
  obtain ⟨Θ,hΘ,hq⟩ := hq
  refine ⟨Δ++Θ,pa_append hΔ hΘ,f _ ?_ ?_⟩
  · exact lifted_weak (fun _ h=>h) (fun q h=>List.mem_append.mpr (.inl h)) hp
  · exact lifted_weak (fun _ h=>h) (fun q h=>List.mem_append.mpr (.inr h)) hq

theorem cp_axiom {n : Nat} {Γ : List (Form n)} {p : Form n} (h : Ax p) : CP Γ p := by
  cases h with
  | base p h => exact cp_old (.ax (.base p h))
  | term t => exact cp_old (.ax (.term t))
  | «notation» g h0 h1 b p h => exact cp_old (.ax (.notation g h0 h1 b p h))
  | induction p =>
    apply cp_old
    rw [←old_pind_eq]
    exact ATG.BinaryPVProof.Derives.ax (.induction p)
  | successorInduction p hp =>
    let q := closeAll (sind p)
    refine ⟨[q],?_,?_⟩
    · intro r hr
      have he : r=q := by simpa using hr
      rw [he]; exact extended_IND_is_printed p hp
    · apply closure_open (sind p)
      apply ATG.BinaryPVProof.Derives.hyp
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q,by simp,rfl⟩))

theorem cp_weak {n : Nat} {Γ Λ : List (Form n)} {p : Form n}
    (hsub : ∀ q∈Γ,q∈Λ) (h : CP Γ p) : CP Λ p := by
  obtain ⟨Δ,hΔ,hd⟩ := h
  exact ⟨Δ,hΔ,lifted_weak hsub (fun _ h=>h) hd⟩

theorem cp_sub {n m : Nat} {Γ : List (Form n)} {p : Form n}
    (s : Sub n m) (h : CP Γ p) : CP (Γ.map (subst s)) (subst s p) := by
  obtain ⟨Δ,hΔ,hd⟩ := h
  have he := ATG.BinaryPVProof.Derives.sub s hd
  rw [List.map_append,raised_sub,old_map_sub,old_subst_eq] at he
  exact ⟨Δ,hΔ,he⟩

theorem cp_impI {n : Nat} {Γ : List (Form n)} {p q : Form n} (h : CP (p::Γ) q) : CP Γ (.imp p q) := by
  obtain ⟨Δ,hΔ,hd⟩ := h
  exact ⟨Δ,hΔ,ATG.BinaryPVProof.Derives.impI hd⟩

theorem cp_notI {n : Nat} {Γ : List (Form n)} {p : Form n} (h : CP (p::Γ) .falsum) : CP Γ (.not p) := by
  obtain ⟨Δ,hΔ,hd⟩ := h
  exact ⟨Δ,hΔ,ATG.BinaryPVProof.Derives.notI hd⟩

theorem cp_orE {n : Nat} {Γ : List (Form n)} {p q r : Form n}
    (hpq : CP Γ (.or p q)) (hp : CP (p::Γ) r) (hq : CP (q::Γ) r) : CP Γ r := by
  obtain ⟨Δ,hΔ,hpq⟩ := hpq
  obtain ⟨Θ,hΘ,hp⟩ := hp
  obtain ⟨Ξ,hΞ,hq⟩ := hq
  refine ⟨Δ++(Θ++Ξ),pa_append hΔ (pa_append hΘ hΞ),?_⟩
  apply ATG.BinaryPVProof.Derives.orE
  · exact lifted_weak (fun _ h=>h) (fun _ h=>List.mem_append.mpr (.inl h)) hpq
  · exact lifted_weak (fun _ h=>h) (fun _ h=>List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))) hp
  · exact lifted_weak (fun _ h=>h) (fun _ h=>List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))) hq

theorem cp_allI {n : Nat} {Γ : List (Form n)} {p : Form (n+1)}
    (h : CP (Γ.map up) p) : CP Γ (.all p) := by
  obtain ⟨Δ,hΔ,hd⟩ := h
  refine ⟨Δ,hΔ,ATG.BinaryPVProof.Derives.allI ?_⟩
  rw [List.map_append,raised_up,old_map_up]; exact hd

theorem cp_allE {n : Nat} {Γ : List (Form n)} {p : Form (n+1)}
    (t : Term n) (h : CP Γ (.all p)) : CP Γ (instanceOf p t) := by
  apply cp_unary _ h
  intro Λ hd
  rw [←old_instance_eq]; exact ATG.BinaryPVProof.Derives.allE t hd

theorem cp_exI {n : Nat} {Γ : List (Form n)} {p : Form (n+1)}
    (t : Term n) (h : CP Γ (instanceOf p t)) : CP Γ (.some p) := by
  apply cp_unary _ h
  intro Λ hd
  rw [←old_instance_eq] at hd
  exact ATG.BinaryPVProof.Derives.exI t hd

theorem cp_exE {n : Nat} {Γ : List (Form n)} {p : Form (n+1)} {q : Form n}
    (hp : CP Γ (.some p)) (hq : CP (p::Γ.map up) (up q)) : CP Γ q := by
  obtain ⟨Δ,hΔ,hp⟩ := hp
  obtain ⟨Θ,hΘ,hq⟩ := hq
  refine ⟨Δ++Θ,pa_append hΔ hΘ,?_⟩
  apply ATG.BinaryPVProof.Derives.exE
  · exact lifted_weak (fun _ h=>h) (fun _ h=>List.mem_append.mpr (.inl h)) hp
  · rw [List.map_append,raised_up,old_map_up,old_up_eq]
    exact lifted_weak (fun _ h=>h) (fun _ h=>List.mem_append.mpr (.inr h)) hq

-- Every extended derivation, with arbitrary free context, now becomes the
-- exact old object derivation with finitely many universally closed printed
-- axioms. No appeal to semantic soundness or first-order completeness.
theorem extended_to_CP {n : Nat} {Γ : List (Form n)} {p : Form n} (d : Derives Γ p) : CP Γ p := by
  induction d with
  | hyp h => exact cp_old (.hyp h)
  | ax h => exact cp_axiom h
  | weak hsub _ ih => exact cp_weak hsub ih
  | sub s _ ih => exact cp_sub s ih
  | falseE _ ih => exact cp_unary (fun _ h=>.falseE h) ih
  | impI _ ih => exact cp_impI ih
  | impE _ _ ih1 ih2 => exact cp_binary (fun _ h k=>.impE h k) ih1 ih2
  | andI _ _ ih1 ih2 => exact cp_binary (fun _ h k=>.andI h k) ih1 ih2
  | andL _ ih => exact cp_unary (fun _ h=>.andL h) ih
  | andR _ ih => exact cp_unary (fun _ h=>.andR h) ih
  | orL _ ih => exact cp_unary (fun _ h=>.orL h) ih
  | orR _ ih => exact cp_unary (fun _ h=>.orR h) ih
  | orE _ _ _ ih0 ih1 ih2 => exact cp_orE ih0 ih1 ih2
  | notI _ ih => exact cp_notI ih
  | notE _ _ ih1 ih2 => exact cp_binary (fun _ h k=>.notE h k) ih1 ih2
  | dne _ ih => exact cp_unary (fun _ h=>.dne h) ih
  | allI _ ih => exact cp_allI ih
  | allE t _ ih => exact cp_allE t ih
  | exI t _ ih => exact cp_exI t ih
  | exE _ _ ih1 ih2 => exact cp_exE ih1 ih2
  | eqRefl a => exact cp_old (.eqRefl a)
  | eqReplace p a b _ _ ih1 ih2 =>
    apply cp_binary _ ih1 ih2
    intro Λ h k
    rw [←old_instance_eq] at k ⊢
    exact ATG.BinaryPVProof.Derives.eqReplace p a b h k

-- Exactly the previous archived PrintedProvable body, with restored old Derives.
def PrintedProvableOriginal (p : Form 0) : Prop := ∃ Γ : List (Form 0), (∀ q∈Γ,PrintedAx q) ∧ OldDerives Γ p

theorem raised_zero (Δ : List (Form 0)) : Raised 0 Δ = Δ := by
  unfold Raised
  induction Δ with
  | nil => rfl
  | cons q Δ ih => simp only [List.map_cons,raise_zero,ih]

theorem close_raised {Δ : List (Form 0)} :
    ∀ {n : Nat} (p : Form n), OldDerives (Raised n Δ) p → OldDerives Δ (closeAll p)
  | 0,p,h => by rw [raised_zero] at h; exact h
  | n+1,p,h => by
    apply close_raised (.all p)
    apply ATG.BinaryPVProof.Derives.allI
    rw [raised_up]; exact h

theorem extended_printed {n : Nat} (p : Form n) (h : Derives [] p) :
    PrintedProvableOriginal (closeAll p) := by
  obtain ⟨Δ,hΔ,hd⟩ := extended_to_CP h
  exact ⟨Δ,hΔ,close_raised p hd⟩

theorem printed_lessCorrect (a b : Term 2) : PrintedProvableOriginal (closeAll (lessCorrectF a b)) :=
  extended_printed _ (lessCorrect_source a b)
theorem printed_lessSucc : PrintedProvableOriginal (closeAll lessSucc) :=
  extended_printed _ lessSucc_source
theorem printed_proof_all_paid : PrintedProvableOriginal (closeAll (.all (embedOpen (invOpen proofScan pIdx1 pIdx2)))) :=
  extended_printed _ proof_all_paid_closed_source
theorem printed_goal_all_paid : PrintedProvableOriginal (closeAll (.all (embedOpen (invOpen goalScan gIdx1 gIdx2)))) :=
  extended_printed _ goal_all_paid_closed_source

-- The prior extracted PrintedAx used the extension's substitution in
-- PIND/ordinaryIND. Restore the exact archived old-substitution definitions
-- separately, and prove transport by syntactic equalities, never semantics.
theorem archive_close_eq : ∀ {n : Nat} (p : Form n), Archived.closeAll p = closeAll p
  | 0,p => rfl
  | n+1,p => archive_close_eq (.all p)

theorem archive_ordinary_eq {n : Nat} (p : BForm (n+1)) :
    Archived.ordinaryIND p = ordinaryIND p := by
  unfold Archived.ordinaryIND ordinaryIND Archived.ordinaryParent ordinaryParent
  rw [old_instance_eq,old_subst_eq]

theorem archive_printedAx {p : Form 0} (h : PrintedAx p) : Archived.PrintedAx p := by
  cases h with
  | basic p h =>
    rw [←archive_close_eq]
    exact Archived.PrintedAx.basic p h
  | comp t =>
    rw [←archive_close_eq]
    exact Archived.PrintedAx.comp t
  | «notation» g h0 h1 b p h =>
    rw [←archive_close_eq]
    exact Archived.PrintedAx.notation g h0 h1 b p h
  | pind p =>
    rw [←old_pind_eq,←archive_close_eq]
    exact Archived.PrintedAx.pind p
  | ordinary p =>
    rw [←archive_ordinary_eq,←archive_close_eq]
    exact Archived.PrintedAx.ordinary p

theorem exact_archived_transfer {n : Nat} (p : Form n) (h : Derives [] p) :
    Archived.PrintedProvable (Archived.closeAll p) := by
  rw [archive_close_eq]
  obtain ⟨Δ,hΔ,hd⟩ := extended_printed p h
  exact ⟨Δ,fun r hr=>archive_printedAx (hΔ r hr),hd⟩

theorem archived_lessCorrect (a b : Term 2) : Archived.PrintedProvable (Archived.closeAll (lessCorrectF a b)) :=
  exact_archived_transfer _ (lessCorrect_source a b)
theorem archived_lessSucc : Archived.PrintedProvable (Archived.closeAll lessSucc) :=
  exact_archived_transfer _ lessSucc_source
theorem archived_proof_all_paid : Archived.PrintedProvable (Archived.closeAll (.all (embedOpen (invOpen proofScan pIdx1 pIdx2)))) :=
  exact_archived_transfer _ proof_all_paid_closed_source
theorem archived_goal_all_paid : Archived.PrintedProvable (Archived.closeAll (.all (embedOpen (invOpen goalScan gIdx1 gIdx2)))) :=
  exact_archived_transfer _ goal_all_paid_closed_source

-- Concrete receipt-local corollaries of the completed all-paid PIND.
-- A universal closure over the first variable can be reopened by shifting
-- the retained free parameters and instantiating its unchanged first slot.
theorem reopen_first {n : Nat} (p : Form (n+1)) (h : Derives [] (.all p)) : Derives [] p := by
  have hs := Derives.sub (shiftSub n) h
  have he := Derives.allE (.var 0) hs
  change Derives [] (subst (plug (.var 0)) (subst (liftSub (shiftSub n)) p)) at he
  rw [subst_form_comp] at he
  have ht : (fun j=>substTerm (plug (.var 0 : Term (n+1))) (liftSub (shiftSub n) j)) = Term.var := by
    funext j; cases j using Fin.cases
    · rfl
    · exact subst_weaken_term (.var 0) (.var _)
  rw [ht,subst_form_id] at he; exact he

theorem pass_proofCode_scan : Derives [] (.imp (passAt proofCode (yvar : Term 7)) (passAt proofScan yvar)) := by
  have h0 : Derives [] (.imp (.eq (.app proofCode (vars 6)) C1) (.eq pProofScan C1)) := by
    apply Derives.impI
    have h : Derives [.eq (.app proofCode (vars 6)) C1] (.eq (.app proofCode (vars 6)) C1) := Derives.hyp (by simp)
    exact Derives.andR (Derives.andR (Derives.andR (Derives.andR (proofCode_passes_components h))))
  let s : Sub 6 7 := Fin.cases yvar param
  have hs := Derives.sub s h0
  have hp : substTerm s pProofScan = idxCode proofScan yvar := rfl
  have ht : substTerm s (.app proofCode (vars 6)) = idxCode proofCode yvar := rfl
  simpa only [List.map_nil,subst,subst_const_one,hp,ht,passAt] using hs

theorem pass_goalCode_scan : Derives [] (.imp (passAt goalCode (yvar : Term 6)) (passAt goalScan yvar)) := by
  have h0 : Derives [] (.imp (.eq (.app goalCode (vars 5)) C1) (.eq gScan C1)) := by
    apply Derives.impI
    have h : Derives [.eq (.app goalCode (vars 5)) C1] (.eq (.app goalCode (vars 5)) C1) := Derives.hyp (by simp)
    exact Derives.andR (Derives.andR (goalCode_passes_components h))
  let s : Sub 5 6 := Fin.cases yvar param
  have hs := Derives.sub s h0
  have hp : substTerm s gScan = idxCode goalScan yvar := rfl
  have ht : substTerm s (.app goalCode (vars 5)) = idxCode goalCode yvar := rfl
  simpa only [List.map_nil,subst,subst_const_one,hp,ht,passAt] using hs

def proofLocalActual : Form 7 :=
  .and (.eq (proofFactorsAt (lenT qvar) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)).1 C1)
       (.eq (proofFactorsAt (lenT qvar) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)).2 C1)
def proofLocalClaim : Form 7 :=
  .imp (.and (passAt proofCode yvar) (strictF (lenT qvar) (lenT yvar))) proofLocalActual

theorem proof_receipt_local_source : Derives [] proofLocalClaim := by
  apply Derives.impI
  let Γ : List (Form 7) := [.and (passAt proofCode yvar) (strictF (lenT qvar) (lenT yvar))]
  have h : Derives Γ (.and (passAt proofCode yvar) (strictF (lenT qvar) (lenT yvar))) := Derives.hyp (by simp [Γ])
  have hp := Derives.impE (weak0 pass_proofCode_scan) (Derives.andL h)
  have hl := Derives.impE (Derives.andR (weak0 (lessCorrect_source (lenT qvar) (lenT yvar)))) (Derives.andR h)
  have hinv : Derives [] (invAt proofScan pIdx1 pIdx2 yvar) := reopen_first _ proof_all_paid_closed_source
  have ht := Derives.impE (weak0 hinv) (Derives.andI hp hl)
  exact Derives.andI
    (eq_trans_obj (eq_symm_object (weak0 (pIdx1_def (lenT qvar)))) (Derives.andL ht))
    (eq_trans_obj (eq_symm_object (weak0 (pIdx2_def (lenT qvar)))) (Derives.andR ht))

def goalLocalActual : Form 6 :=
  .and (.eq (goalFactorsAt (lenT qvar) (.var 2) (.var 3) (.var 4) (.var 5)).1 C1)
       (.eq (goalFactorsAt (lenT qvar) (.var 2) (.var 3) (.var 4) (.var 5)).2 C1)
def goalLocalClaim : Form 6 :=
  .imp (.and (passAt goalCode yvar) (strictF (lenT qvar) (lenT yvar))) goalLocalActual

theorem goal_receipt_local_source : Derives [] goalLocalClaim := by
  apply Derives.impI
  let Γ : List (Form 6) := [.and (passAt goalCode yvar) (strictF (lenT qvar) (lenT yvar))]
  have h : Derives Γ (.and (passAt goalCode yvar) (strictF (lenT qvar) (lenT yvar))) := Derives.hyp (by simp [Γ])
  have hp := Derives.impE (weak0 pass_goalCode_scan) (Derives.andL h)
  have hl := Derives.impE (Derives.andR (weak0 (lessCorrect_source (lenT qvar) (lenT yvar)))) (Derives.andR h)
  have hinv : Derives [] (invAt goalScan gIdx1 gIdx2 yvar) := reopen_first _ goal_all_paid_closed_source
  have ht := Derives.impE (weak0 hinv) (Derives.andI hp hl)
  exact Derives.andI
    (eq_trans_obj (eq_symm_object (weak0 (gIdx1_def (lenT qvar)))) (Derives.andL ht))
    (eq_trans_obj (eq_symm_object (weak0 (gIdx2_def (lenT qvar)))) (Derives.andR ht))

-- The explicit original goal row has an in-bounds proof-row pointer in
-- primitive arithmetic, not merely a true bit from the evaluator.
def goalLocalPrimitive : Form 6 :=
  let i := lenT (qvar : Term 6)
  let j := mulT C2 i
  let idx := sliceT (.var 2) (.var 5) j
  let want := sliceT (.var 2) (.var 5) (succT j)
  .and (strictF idx (lenT (.var 4))) (.eq (eqT want (rowField (.var 2) (.var 3) idx C0)) C1)

theorem goal_receipt_primitive_source :
    Derives [] (.imp (.and (passAt goalCode yvar) (strictF (lenT qvar) (lenT yvar))) goalLocalPrimitive) := by
  apply Derives.impI
  let Γ : List (Form 6) := [.and (passAt goalCode yvar) (strictF (lenT qvar) (lenT yvar))]
  have h : Derives Γ (.and (passAt goalCode yvar) (strictF (lenT qvar) (lenT yvar))) := Derives.hyp (by simp [Γ])
  have ht := Derives.impE (weak0 goal_receipt_local_source) h
  let idx := sliceT (.var 2 : Term 6) (.var 5) (mulT C2 (lenT qvar))
  have hidx : Derives Γ (.eq (lessT idx (lenT (.var 4))) C1) := Derives.andL ht
  exact Derives.andI (Derives.impE (Derives.andL (weak0 (lessCorrect_source idx (lenT (.var 4))))) hidx) (Derives.andR ht)

theorem archived_proof_receipt_local : Archived.PrintedProvable (Archived.closeAll proofLocalClaim) :=
  exact_archived_transfer _ proof_receipt_local_source
theorem archived_goal_receipt_local : Archived.PrintedProvable (Archived.closeAll goalLocalClaim) :=
  exact_archived_transfer _ goal_receipt_local_source
theorem archived_goal_receipt_primitive :
    Archived.PrintedProvable (Archived.closeAll (.imp (.and (passAt goalCode yvar) (strictF (lenT qvar) (lenT yvar))) goalLocalPrimitive)) :=
  exact_archived_transfer _ goal_receipt_primitive_source

#print axioms reopen_first
#print axioms pass_proofCode_scan
#print axioms pass_goalCode_scan
#print axioms proof_receipt_local_source
#print axioms goal_receipt_local_source
#print axioms goal_receipt_primitive_source
#print axioms archived_proof_receipt_local
#print axioms archived_goal_receipt_local
#print axioms archived_goal_receipt_primitive
#print axioms archive_close_eq
#print axioms archive_ordinary_eq
#print axioms archive_printedAx
#print axioms exact_archived_transfer
#print axioms archived_lessCorrect
#print axioms archived_lessSucc
#print axioms archived_proof_all_paid
#print axioms archived_goal_all_paid
#print axioms extended_to_CP
#print axioms extended_printed
#print axioms printed_lessCorrect
#print axioms printed_lessSucc
#print axioms printed_proof_all_paid
#print axioms printed_goal_all_paid
#print axioms baseTerm_L
#print axioms baseOpen_LSharp
#print axioms extended_IND_is_printed
#print axioms subst_form_comp
#print axioms subst_form_id
#print axioms raise_subst
#print axioms raise_zero
#print axioms closure_specialize
#print axioms closure_open
end
end D2106
