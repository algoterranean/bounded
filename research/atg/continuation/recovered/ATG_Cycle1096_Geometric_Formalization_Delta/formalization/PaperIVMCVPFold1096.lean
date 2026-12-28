import PaperIIIV0MoreArith
namespace ATG.PaperIVMCVPFold1096
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
def foldEnv {M:Model} (A E V:M.Str):SEnv M := fun i=>if i=0 then A else if i=1 then E else V
def andPrefix : Formula :=
  (iff (bit (free 0) 0) (all (free 0) fun u=>imp (lt u (free 0)) (imp (bit u 1) (bit u 2)))) 0
def orPrefix : Formula :=
  (iff (bit (free 0) 0) (existsN (free 0) fun u=>and (lt u (free 0)) (and (bit u 1) (bit u 2)))) 0
def AndPrefix (M:Model)(t:M.Num)(A E V:M.Str):Prop :=
  M.bit t A ↔ ∀ u,strict M u t→M.bit u E→M.bit u V
def OrPrefix (M:Model)(t:M.Num)(A E V:M.Str):Prop :=
  M.bit t A ↔ ∃ u,strict M u t∧M.bit u E∧M.bit u V
theorem and_prefix_sem (M:Model)(n:NEnv M)(A E V:M.Str) :
    Eval M n (foldEnv A E V) andPrefix ↔ AndPrefix M (n 0) A E V :=by
  simp only [andPrefix,AndPrefix,foldEnv,iff,all,eq,lt,imp,bit,free,PaperI.NativeFormula.and,Eval,evalTerm,push,strict,
    Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,if_true,if_false]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨fun h u hu he=>h1 h u hu.1 hu he,fun h=>h2 (fun u _ hu he=>h u hu he)⟩
  · intro h
    exact ⟨fun b u _ hu he=>h.mp b u hu he,fun b=>h.mpr (fun u hu he=>b u hu.1 hu he)⟩
theorem or_prefix_sem (M:Model)(n:NEnv M)(A E V:M.Str) :
    Eval M n (foldEnv A E V) orPrefix ↔ OrPrefix M (n 0) A E V :=by
  simp only [orPrefix,OrPrefix,foldEnv,iff,existsN,eq,lt,imp,bit,free,PaperI.NativeFormula.and,Eval,evalTerm,push,strict,
    Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,if_true,if_false]
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro h
      obtain ⟨u,_,hu,he,hv⟩:=h1 h
      exact ⟨u,hu,he,hv⟩
    · rintro ⟨u,hu,he,hv⟩
      exact h2 ⟨u,hu.1,hu,he,hv⟩
  · intro h
    constructor
    · intro b
      obtain ⟨u,hu,he,hv⟩:=h.mp b
      exact ⟨u,hu.1,hu,he,hv⟩
    · rintro ⟨u,_,hu,he,hv⟩
      exact h.mpr ⟨u,hu,he,hv⟩
theorem model_and_fold (M:Model)(HV:Satisfies M V0.Axiom)(g:M.Num)(A E V:M.Str)
    (hzero:M.bit M.zero A)
    (hstep:∀ t,strict M t g→(M.bit (suc M t) A↔M.bit t A∧(M.bit t E→M.bit t V))) :
    AndPrefix M g A E V :=by
  let s:=foldEnv A E V
  let F:=basic_facts M HV s
  let n:NEnv M:=fun _=>M.zero
  have h0:AndPrefix M M.zero A E V:=by
    constructor
    · intro _ u hu _
      exact False.elim (hu.2 (F.B7 _ _ hu.1 (F.B9 _)))
    · intro _
      exact hzero
  have hs(t:M.Num)(ht:strict M t g)(h:AndPrefix M t A E V):
      AndPrefix M (suc M t) A E V:=by
    unfold AndPrefix at h ⊢
    rw [hstep t ht]
    constructor
    · rintro ⟨ha,hb⟩ u hu he
      have hul: M.le u t:=(F.B11 _ _).mpr hu
      by_cases heq:u=t
      · subst u; exact hb he
      · exact h.mp ha u ⟨hul,heq⟩ he
    · intro hnext
      refine ⟨h.mpr (fun u hu he=>hnext u ((F.B11 _ _).mp hu.1) he),?_⟩
      exact hnext t ((F.B11 _ _).mp (le_refl F t))
  exact (and_prefix_sem M (push g n) A E V).mp
    (bounded_induction F HV andPrefix n s g ((and_prefix_sem M (push M.zero n) A E V).mpr h0)
      (fun t ht h=> (and_prefix_sem M (push (suc M t) n) A E V).mpr (hs t ht ((and_prefix_sem M (push t n) A E V).mp h))))
theorem model_or_fold (M:Model)(HV:Satisfies M V0.Axiom)(g:M.Num)(A E V:M.Str)
    (hzero:¬M.bit M.zero A)
    (hstep:∀ t,strict M t g→(M.bit (suc M t) A↔M.bit t A∨(M.bit t E∧M.bit t V))) :
    OrPrefix M g A E V :=by
  let s:=foldEnv A E V
  let F:=basic_facts M HV s
  let n:NEnv M:=fun _=>M.zero
  have h0:OrPrefix M M.zero A E V:=by
    constructor
    · intro h
      exact False.elim (hzero h)
    · rintro ⟨u,hu,_,_⟩
      exact False.elim (hu.2 (F.B7 _ _ hu.1 (F.B9 _)))
  have hs(t:M.Num)(ht:strict M t g)(h:OrPrefix M t A E V):
      OrPrefix M (suc M t) A E V:=by
    unfold OrPrefix at h ⊢
    rw [hstep t ht]
    constructor
    · rintro (ha|⟨he,hv⟩)
      · obtain ⟨u,hu,he,hv⟩:=h.mp ha
        exact ⟨u,(F.B11 _ _).mp hu.1,he,hv⟩
      · exact ⟨t,(F.B11 _ _).mp (le_refl F t),he,hv⟩
    · rintro ⟨u,hu,he,hv⟩
      have hul:M.le u t:=(F.B11 _ _).mpr hu
      by_cases heq:u=t
      · subst u; exact Or.inr ⟨he,hv⟩
      · exact Or.inl (h.mpr ⟨u,⟨hul,heq⟩,he,hv⟩)
  exact (or_prefix_sem M (push g n) A E V).mp
    (bounded_induction F HV orPrefix n s g ((or_prefix_sem M (push M.zero n) A E V).mpr h0)
      (fun t ht h=> (or_prefix_sem M (push (suc M t) n) A E V).mpr (hs t ht ((or_prefix_sem M (push t n) A E V).mp h))))
#print axioms and_prefix_sem
#print axioms or_prefix_sem
#print axioms model_and_fold
#print axioms model_or_fold
end ATG.PaperIVMCVPFold1096
