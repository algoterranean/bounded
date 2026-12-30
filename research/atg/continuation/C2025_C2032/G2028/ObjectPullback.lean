import BinaryPVProof
/-! Exact natural-deduction proof composition for finite normalized KPT
sources. No semantic validity ⇒ derivability conversion. -/
namespace ATG.G2028
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
noncomputable section

def fails {n : Nat} : List (Form n) → Form n
 | [] => .falsum
 | a::as => .or (.not a) (fails as)

theorem subst_fails {n m : Nat} (s : Sub n m) (old : List (Form n)) :
 subst s (fails old) = fails (old.map (subst s)) := by
 induction old with
 | nil => rfl
 | cons a as ih => simp [fails,subst,ih]

-- A derivability-valued alignment stores actual object-language proofs.
inductive Aligned {n : Nat} (Γ : List (Form n)) :
 List (Form n) → List (Form n) → Prop where
 | nil : Aligned Γ [] []
 | cons {p q : Form n} {old new : List (Form n)} :
     Derives Γ (.imp q p) → Aligned Γ old new → Aligned Γ (p::old) (q::new)

theorem aligned_weak {n : Nat} {Γ Δ : List (Form n)}
 (inc : ∀ a∈Γ, a∈Δ) {old new : List (Form n)} (h : Aligned Γ old new) :
 Aligned Δ old new := by
 induction h with
 | nil => exact .nil
 | cons h a ih => exact .cons (.weak inc h) ih

theorem contra_object {n : Nat} {Γ : List (Form n)} {p q : Form n}
 (h : Derives Γ (.imp q p)) : Derives Γ (.imp (.not p) (.not q)) := by
 apply Derives.impI
 apply Derives.notI
 apply Derives.notE (p:=p)
 · exact .hyp (by simp)
 · apply Derives.impE
   · apply Derives.weak (Γ:=Γ) (Δ:=q :: .not p :: Γ) _ h
     intro a ha; simp [ha]
   · exact .hyp (by simp)

theorem pull_fail {n : Nat} (old : List (Form n)) :
 ∀ (new : List (Form n)) (Γ : List (Form n)), Aligned Γ old new →
 Derives Γ (fails old) → Derives Γ (fails new) := by
 induction old with
 | nil =>
    intro new Γ h failure
    cases h
    exact failure
 | cons p old ih =>
    intro new Γ h failure
    cases h with
    | @cons _ q _ new hp ht =>
      apply Derives.orE failure
      · apply Derives.orL
        apply Derives.impE (p:=.not p)
        · apply Derives.weak (Γ:=Γ) _ (contra_object hp)
          intro a ha; simp [ha]
        · exact .hyp (by simp)
      · apply Derives.orR
        apply ih new (fails old::Γ)
        · exact aligned_weak (fun a ha => List.mem_cons_of_mem _ ha) ht
        · exact .hyp (by simp)

-- Substitution is the genuine BinaryPVProof.sub constructor, not truth
-- preservation or a semantic axiom.
theorem substituted_pullback {n m : Nat} (s : Sub n m)
 (old : List (Form n)) (new : List (Form m))
 (oldProof : Derives [] (fails old))
 (bridges : Aligned [] (old.map (subst s)) new) :
 Derives [] (fails new) := by
 apply pull_fail (old.map (subst s)) new [] bridges
 have h := Derives.sub s oldProof
 simpa [subst_fails] using h

theorem guard_pullback {n m : Nat} (s : Sub n m)
 (old : List (Form n)) (new : List (Form m)) (oldGuard : Form n) (newGuard : Form m)
 (oldProof : Derives [] (.imp oldGuard (fails old)))
 (guardProof : Derives [] (.imp newGuard (subst s oldGuard)))
 (bridges : Aligned [newGuard] (old.map (subst s)) new) :
 Derives [] (.imp newGuard (fails new)) := by
 apply Derives.impI
 apply pull_fail (old.map (subst s)) new [newGuard] bridges
 apply Derives.impE (p:=subst s oldGuard)
 · have h := Derives.sub s oldProof
   have hh : Derives [] (.imp (subst s oldGuard) (fails (old.map (subst s)))) := by
      simpa [subst,subst_fails] using h
   exact .weak (by simp) hh
 · apply Derives.impE (p:=newGuard)
   · exact .weak (by simp) guardProof
   · exact .hyp (by simp)

abbrev Lit := Nat × Bool

def litForm {n : Nat} (atom : Nat → Form n) (l : Lit) : Form n :=
 if l.2 then atom l.1 else .not (atom l.1)

def clauseForm {n : Nat} (atom : Nat → Form n) : List Lit → Form n
 | [] => .falsum
 | l::ls => .or (litForm atom l) (clauseForm atom ls)

theorem clause_intro {n : Nat} {Γ : List (Form n)} {atom : Nat → Form n}
 (C : List Lit) (l : Lit) (hm : l∈C) (h : Derives Γ (litForm atom l)) :
 Derives Γ (clauseForm atom C) := by
 induction C with
 | nil => simp at hm
 | cons a as ih =>
   rcases List.mem_cons.mp hm with he | ht
   · subst a
     exact .orL h
   · exact .orR (ih ht)

theorem clause_elim {n : Nat} (atom : Nat → Form n) (C : List Lit) :
 ∀ (Γ : List (Form n)) (r : Form n), Derives Γ (clauseForm atom C) →
 (∀ l∈C, Derives (litForm atom l::Γ) r) → Derives Γ r := by
 induction C with
 | nil =>
   intro Γ r h cases
   exact .falseE h
 | cons l ls ih =>
   intro Γ r h cases
   apply Derives.orE h
   · exact cases l (by simp)
   · apply ih (clauseForm atom ls::Γ) r
     · exact .hyp (by simp)
     · intro j hj
       apply Derives.weak (Γ:=litForm atom j::Γ) _
         (cases j (List.mem_cons_of_mem _ hj))
       intro a ha
       simp only [List.mem_cons] at ha ⊢
       rcases ha with h0 | ht
       · exact Or.inl h0
       · exact Or.inr (Or.inr ht)

theorem weakening_object {n : Nat} {Γ : List (Form n)} (atom : Nat → Form n)
 (C D : List Lit) (sub : ∀ l∈C, l∈D) (h : Derives Γ (clauseForm atom C)) :
 Derives Γ (clauseForm atom D) := by
 apply clause_elim atom C Γ (clauseForm atom D) h
 intro l hl
 exact clause_intro D l (sub l hl) (.hyp (by simp))

def resolved (C D : List Lit) (v : Nat) (b : Bool) : List Lit :=
 C.filter (fun l => l != (v,b)) ++ D.filter (fun l => l != (v,!b))

theorem opposite_false {n : Nat} {Γ : List (Form n)} (atom : Nat → Form n)
 (v : Nat) (b : Bool)
 (h : Derives Γ (litForm atom (v,b))) (k : Derives Γ (litForm atom (v,!b))) :
 Derives Γ .falsum := by
 cases b
 · exact .notE h k
 · exact .notE k h

theorem resolution_object {n : Nat} {Γ : List (Form n)} (atom : Nat → Form n)
 (C D : List Lit) (v : Nat) (b : Bool)
 (hc : Derives Γ (clauseForm atom C)) (hd : Derives Γ (clauseForm atom D)) :
 Derives Γ (clauseForm atom (resolved C D v b)) := by
 apply clause_elim atom C Γ (clauseForm atom (resolved C D v b)) hc
 intro l hl
 by_cases hp : l = (v,b)
 · subst l
   apply clause_elim atom D (litForm atom (v,b)::Γ)
     (clauseForm atom (resolved C D v b))
   · exact .weak (fun a ha => List.mem_cons_of_mem _ ha) hd
   · intro j hj
     by_cases hn : j = (v,!b)
     · subst j
       exact .falseE (opposite_false atom v b (.hyp (by simp)) (.hyp (by simp)))
     · apply clause_intro (resolved C D v b) j
       · unfold resolved
         apply List.mem_append.mpr
         right
         apply List.mem_filter.mpr
         exact ⟨hj,by simpa using hn⟩
       · exact .hyp (by simp)
 · apply clause_intro (resolved C D v b) l
   · unfold resolved
     apply List.mem_append.mpr
     left
     apply List.mem_filter.mpr
     exact ⟨hl,by simpa using hp⟩
   · exact .hyp (by simp)

-- Explicit previous-proof-context receipts, not expansion into a proof tree.
inductive ProofChain {n : Nat} : List (Form n) → List (Form n) → Prop where
 | nil {Γ : List (Form n)} : ProofChain Γ []
 | cons {Γ : List (Form n)} {p : Form n} {ps : List (Form n)} :
     Derives Γ p → ProofChain (p::Γ) ps → ProofChain Γ (p::ps)

theorem cut_object {n : Nat} {Γ : List (Form n)} {p q : Form n}
 (hp : Derives Γ p) (hq : Derives (p::Γ) q) : Derives Γ q :=
 Derives.impE (Derives.impI hq) hp

theorem chain_discharge {n : Nat} {Γ : List (Form n)} {ps : List (Form n)}
 (h : ProofChain Γ ps) (q : Form n) (fin : Derives (ps.reverse ++ Γ) q) :
 Derives Γ q := by
 induction h with
 | nil => exact fin
 | @cons Γ p ps hp hs ih =>
   apply cut_object hp
   apply ih
   simpa [List.reverse_cons,List.append_assoc] using fin

theorem clause_hyp {n : Nat} (atom : Nat → Form n)
 (cs : List (List Lit)) (i : Nat) (h : i<cs.length) :
 Derives (cs.map (clauseForm atom)) (clauseForm atom cs[i]) :=
 .hyp (List.mem_map.mpr ⟨cs[i],List.getElem_mem h,rfl⟩)

theorem dec_sub (C D : List Lit) (h : C.all (fun l => D.contains l)=true) :
 ∀ l∈C, l∈D := by
 intro l hl
 exact List.contains_iff_mem.mp ((List.all_eq_true.mp h) l hl)

-- Exact Boolean skeleton of ROOT1264/L1289 old Q. Static includes
-- legal code, degree and actual packet branch conventions.
def qForm {n : Nat} (S M Y N V : Form n) : Form n :=
 .and S (.or (.not M) (.or Y (.and N (.not V))))

-- These FIVE object derivations are the actual proof obligations on a
-- legal marked transport branch, not assumed semantic entailments.
theorem q_transport_logic {n : Nat} {Γ : List (Form n)}
 (S M Y N V S' M' Y' N' V' : Form n)
 (hs : Derives Γ (.imp S' S)) (hm : Derives Γ (.imp (.not M') (.not M)))
 (hy : Derives Γ (.imp Y' Y)) (hn : Derives Γ (.imp N' N))
 (hv : Derives Γ (.imp V V')) :
 Derives Γ (.imp (qForm S' M' Y' N' V') (qForm S M Y N V)) := by
 apply Derives.impI
 let Q' := qForm S' M' Y' N' V'
 have hq : Derives (Q'::Γ) (qForm S' M' Y' N' V') := .hyp (by simp [Q'])
 apply Derives.andI
 · exact .impE (.weak (fun a ha => List.mem_cons_of_mem _ ha) hs) (.andL hq)
 · apply Derives.orE (.andR hq)
   · apply Derives.orL
     apply Derives.impE (p:=.not M')
     · apply Derives.weak (Γ:=Γ) _ hm
       intro a ha; simp [ha]
     · exact .hyp (by simp)
   · apply Derives.orR
     apply Derives.orE (p:=Y') (q:=.and N' (.not V')) (.hyp (by simp))
     · apply Derives.orL
       apply Derives.impE (p:=Y')
       · apply Derives.weak (Γ:=Γ) _ hy
         intro a ha; simp [ha]
       · exact .hyp (by simp)
     · apply Derives.orR
       apply Derives.andI
       · apply Derives.impE (p:=N')
         · apply Derives.weak (Γ:=Γ) _ hn
           intro a ha; simp [ha]
         · exact Derives.andL (q:=.not V') (.hyp (by simp))
       · apply Derives.impE (p:=.not V')
         · apply Derives.weak (Γ:=Γ) _ (contra_object hv)
           intro a ha; simp [ha]
         · exact Derives.andR (p:=N') (.hyp (by simp))

-- Handle legal marked, malformed marked, and unmarked branches with
-- explicit object proofs of coverage and each passing implication.
theorem guarded_three {n : Nat} {Γ : List (Form n)}
 (Good Bad Guard T O : Form n)
 (cover : Derives Γ (.or Good (.or Bad Guard)))
 (good : Derives (Good::Γ) (.imp T O))
 (bad : Derives (Bad::Γ) (.imp T O))
 (guard : Derives (Guard::Γ) (.imp T O)) :
 Derives Γ (.imp T O) := by
 apply Derives.orE cover good
 apply Derives.orE (p:=Bad) (q:=Guard) (.hyp (by simp))
 · exact .weak (by intro a ha; simp only [List.mem_cons] at ha ⊢; rcases ha with h|h <;> simp [h]) bad
 · exact .weak (by intro a ha; simp only [List.mem_cons] at ha ⊢; rcases ha with h|h <;> simp [h]) guard

#print axioms q_transport_logic
#print axioms guarded_three
#print axioms clause_hyp
#print axioms dec_sub
#print axioms clause_intro
#print axioms clause_elim
#print axioms weakening_object
#print axioms opposite_false
#print axioms resolution_object
#print axioms cut_object
#print axioms chain_discharge
#print axioms subst_fails
#print axioms aligned_weak
#print axioms contra_object
#print axioms pull_fail
#print axioms substituted_pullback
#print axioms guard_pullback
end
end ATG.G2028
