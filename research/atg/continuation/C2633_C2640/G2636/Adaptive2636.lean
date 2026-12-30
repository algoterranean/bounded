import Std
namespace ATG.G2636
inductive Proposal (X U Z : Type) where
  | ex (x : X) (u : U) (z : Z)
  | univ (x : X)
abbrev Reply (U Z : Type) := U×Z

variable {X U Z : Type}
def success (c : X→U→Bool) (W : Z→Bool) : Proposal X U Z→Prop
  | .ex x u z => c x u=false ∧ W z=true
  | .univ _ => False
def refutes (c : X→U→Bool) (W : Z→Bool) : Proposal X U Z→Reply U Z→Prop
  | .ex x u z, _ => ¬ (c x u=false ∧ W z=true)
  | .univ x, (u,z) => c x u=false ∨ W z=true
/-- Each legal extension refutes the proposal selected at the complete history. -/
inductive Legal (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) : List (Reply U Z)→Prop where
  | nil : Legal S c W []
  | step {h r} : Legal S c W h → refutes c W (S h) r → Legal S c W (h++[r])
/-- Closed support: invalid existential proposals use one fixed dummy;
universal proposals use a nonzero actual supported reply. -/
inductive Supported (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool)
    (dummy : Reply U Z) (M : List (Reply U Z)→Reply U Z→Nat) :
    List (Reply U Z)→Prop where
  | nil : Supported S c W dummy M []
  | exStep {h x u z} : Supported S c W dummy M h →
      S h = .ex x u z → ¬ (c x u=false ∧ W z=true) →
      Supported S c W dummy M (h++[dummy])
  | univStep {h x r} : Supported S c W dummy M h →
      S h = .univ x → M h r≠0 →
      Supported S c W dummy M (h++[r])
/-- Actual bounded search cannot evaluate the factorization; it explores
all locally legal dictionary replies. -/
inductive Search (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z)
    (G : List (Reply U Z)) : List (Reply U Z)→Prop where
  | nil : Search S c W dummy G []
  | exStep {h x u z} : Search S c W dummy G h →
      S h = .ex x u z → ¬ (c x u=false ∧ W z=true) →
      Search S c W dummy G (h++[dummy])
  | univStep {h x r} : Search S c W dummy G h →
      S h = .univ x → r∈G → refutes c W (.univ x) r →
      Search S c W dummy G (h++[r])

def SpanCover (M : List (Reply U Z)→Reply U Z→Nat) (G : List (Reply U Z)) : Prop :=
  ∀ h, (∃ r,M h r≠0) → ∃ r∈G,M h r≠0

theorem supported_legal (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z)
    (M : List (Reply U Z)→Reply U Z→Nat)
    (sound : ∀ h x r, S h=.univ x → M h r≠0 → refutes c W (.univ x) r)
    {h} (hh : Supported S c W dummy M h) : Legal S c W h := by
  induction hh with
  | nil => exact .nil
  | exStep hp he hf ih =>
    apply Legal.step ih
    rw [he];exact hf
  | univStep hp he hn ih =>
    apply Legal.step ih
    rw [he];exact sound _ _ _ he hn

theorem sat_path (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z)
    (M : List (Reply U Z)→Reply U Z→Nat) (G : List (Reply U Z)) (q : Nat)
    (span : SpanCover M G)
    (sound : ∀ h x r, S h=.univ x → M h r≠0 → refutes c W (.univ x) r)
    (cover : ∀ h x, Supported S c W dummy M h → h.length<q →
      S h=.univ x → ∃ r,M h r≠0)
    (wins : ∀ h, Legal S c W h → h.length<q) :
    ∃ h, Search S c W dummy G h ∧ h.length<q ∧ success c W (S h) := by
  by_cases hs : ∃ h, Search S c W dummy G h ∧ h.length<q ∧ success c W (S h)
  · exact hs
  have path : ∀ k≤q, ∃ h, h.length=k ∧ Supported S c W dummy M h ∧ Search S c W dummy G h := by
    intro k
    induction k with
    | zero => intro _;exact ⟨[],rfl,.nil,.nil⟩
    | succ k ih =>
      intro hk
      obtain ⟨h,hlen,hp,hr⟩:=ih (by omega)
      have hlt:h.length<q:=by omega
      cases he:S h with
      | ex x u z =>
        have hf : ¬(c x u=false ∧ W z=true) := by
          intro hv
          exact hs ⟨h,hr,hlt,by rw [he];exact hv⟩
        exact ⟨h++[dummy],by simp [hlen],.exStep hp he hf,.exStep hr he hf⟩
      | univ x =>
        obtain ⟨r,hG,hM⟩:=span h (cover h x hp hlt he)
        exact ⟨h++[r],by simp [hlen],.univStep hp he hM,
          .univStep hr he hG (sound h x r he hM)⟩
  obtain ⟨h,hh,hp,_⟩:=path q (Nat.le_refl _)
  have hlt:=wins h (supported_legal S c W dummy M sound hp)
  omega
/-- Original witness acceptance, not accepting a proposed universal branch
or mistaking lack of dictionary reply for truth. -/
theorem no_false_accept (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (h : List (Reply U Z))
    (hs : success c W (S h)) : ∃ z,W z=true := by
  cases he:S h with
  | ex x u z => exact ⟨z,by rw [he] at hs;exact hs.2⟩
  | univ x => rw [he] at hs;exact False.elim hs
#print axioms supported_legal
#print axioms sat_path
#print axioms no_false_accept
end ATG.G2636
namespace ATG.G2636
variable {X U Z : Type}
def successB (c : X→U→Bool) (W : Z→Bool) : Proposal X U Z→Bool
  | .ex x u z => !(c x u) && W z
  | .univ _ => false
def refutesB (c : X→U→Bool) (W : Z→Bool) : Proposal X U Z→Reply U Z→Bool
  | .ex x u z, _ => c x u || !(W z)
  | .univ x, (u,z) => !(c x u) || W z
theorem successB_exact (c : X→U→Bool) (W : Z→Bool) (p : Proposal X U Z) :
    successB c W p=true ↔ success c W p := by
  cases p <;> simp [successB,success]
theorem refutesB_exact (c : X→U→Bool) (W : Z→Bool) (p : Proposal X U Z) (r : Reply U Z) :
    refutesB c W p r=true ↔ refutes c W p r := by
  cases p with
  | ex x u z => cases h:c x u <;> cases k:W z <;> simp [refutesB,refutes,h,k]
  | univ x => rcases r with ⟨u,z⟩; simp [refutesB,refutes]
def explore (S : List (Reply U Z)→Proposal X U Z) (c : X→U→Bool)
    (W : Z→Bool) (dummy : Reply U Z) (G : List (Reply U Z)) :
    Nat→List (Reply U Z)→Bool
  | 0,h => successB c W (S h)
  | q+1,h => if successB c W (S h) then true else
      match S h with
      | .ex _ _ _ => explore S c W dummy G q (h++[dummy])
      | .univ x => G.any fun r =>
          refutesB c W (.univ x) r && explore S c W dummy G q (h++[r])
theorem explore_back (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (G : List (Reply U Z))
    {h} (hh : Search S c W dummy G h) :
    ∀ q, explore S c W dummy G q h=true →
      explore S c W dummy G (h.length+q) []=true := by
  induction hh with
  | nil => intro q h;simpa using h
  | @exStep h₀ x u z hp he hf ih =>
    intro q ht
    have h' : explore S c W dummy G (q+1) h₀=true := by
      simp only [explore]
      split
      · rfl
      · rw [he];exact ht
    have h'' := ih (q+1) h'
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h''
  | @univStep h₀ x r hp he hG hv ih =>
    intro q ht
    have h' : explore S c W dummy G (q+1) h₀=true := by
      simp only [explore]
      split
      · rfl
      · rw [he]
        apply List.any_eq_true.mpr
        exact ⟨_,hG,by simp [(refutesB_exact _ _ _ _).mpr hv,ht]⟩
    have h'' := ih (q+1) h'
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h''
theorem explore_sound (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (G : List (Reply U Z))
    (q : Nat) (h : List (Reply U Z)) (ht:explore S c W dummy G q h=true) :
    ∃ z,W z=true := by
  induction q generalizing h with
  | zero => exact no_false_accept S c W h ((successB_exact _ _ _).mp ht)
  | succ q ih =>
    simp only [explore] at ht
    split at ht
    · rename_i hs
      exact no_false_accept S c W h ((successB_exact _ _ _).mp hs)
    · split at ht
      · exact ih _ ht
      · obtain ⟨r,hr,hre⟩:=List.any_eq_true.mp ht
        have hb := (Bool.and_eq_true_iff.mp hre).2
        exact ih _ hb
#print axioms explore_back
#print axioms explore_sound
end ATG.G2636
namespace ATG.G2636
variable {X U Z : Type}
theorem bounded_dictionary_search (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z)
    (M : List (Reply U Z)→Reply U Z→Nat) (G : List (Reply U Z)) (q : Nat)
    (span : SpanCover M G)
    (sound : ∀ h x r, S h=.univ x → M h r≠0 → refutes c W (.univ x) r)
    (cover : ∀ h x, Supported S c W dummy M h → h.length<q →
      S h=.univ x → ∃ r,M h r≠0)
    (wins : ∀ h, Legal S c W h → h.length<q) :
    ∃ k<q, explore S c W dummy G k []=true := by
  obtain ⟨h,hs,hl,hv⟩ := sat_path S c W dummy M G q span sound cover wins
  refine ⟨h.length,hl,?_⟩
  have hh := explore_back S c W dummy G hs 0 ((successB_exact _ _ _).mpr hv)
  simpa using hh
#print axioms bounded_dictionary_search
end ATG.G2636
namespace ATG.G2636
variable {F X U Z : Type}
/-- Factorization column generators yield this shared-zero property on
the complete pooled rows (formula,history). No coefficient evaluator. -/
def PooledZero (M : F→List (Reply U Z)→Reply U Z→Nat) (G : List (Reply U Z)) :=
  ∀ f h, (∀ r∈G,M f h r=0) → ∀ r,M f h r=0
theorem pooled_span (M : F→List (Reply U Z)→Reply U Z→Nat) (G : List (Reply U Z))
    (zero : PooledZero M G) (f : F) : SpanCover (M f) G := by
  intro h hh
  by_cases hG : ∃ r∈G,M f h r≠0
  · exact hG
  · have hz : ∀ r∈G,M f h r=0 := by
      intro r hr
      by_cases he : M f h r=0
      · exact he
      · exact False.elim (hG ⟨r,hr,he⟩)
    obtain ⟨r,hr⟩:=hh
    exact False.elim (hr (zero f h hz r))
theorem pooled_accept (M : F→List (Reply U Z)→Reply U Z→Nat)
    (G : List (Reply U Z)) (zero : PooledZero M G)
    (f : F) (S : List (Reply U Z)→Proposal X U Z)
    (c : X→U→Bool) (W : Z→Bool) (dummy : Reply U Z) (q : Nat)
    (sound : ∀ h x r, S h=.univ x → M f h r≠0 → refutes c W (.univ x) r)
    (cover : ∀ h x, Supported S c W dummy (M f) h → h.length<q →
      S h=.univ x → ∃ r,M f h r≠0)
    (wins : ∀ h, Legal S c W h → h.length<q) :
    ∃ k<q, explore S c W dummy G k []=true :=
  bounded_dictionary_search S c W dummy (M f) G q
    (pooled_span M G zero f) sound cover wins
#print axioms pooled_span
#print axioms pooled_accept
end ATG.G2636
