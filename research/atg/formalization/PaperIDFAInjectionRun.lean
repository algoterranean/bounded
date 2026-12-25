import PaperIDFAResidueStep

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3000000
variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)

def residueF (m a t r : E) : P :=
  or (and (le t a) (eq r t))
    (or (and (lt a t) (and (le t (add a a)) (eq (add r t) (add a a))))
      (and (lt (add a a) t) (eq (add r t) (add (succ m) (add a a)))))

def injectedBit : Formula :=
  (existsN (add (free 2) (free 3)) fun t=>existsN (free 1) fun v=>existsN (free 1) fun r=>
    and (lt v (free 1)) (and (eq (free 0) (addr (free 1) t v))
      (and (residueF (free 1) (free 2) t r) (atRow (free 1) r v 0)))) 0

def injEnv (m a b : M.Num) : NEnv M := fun i=>if i=0 then m else if i=1 then a else b

theorem injectedBit_sem (M : Model) (m a b x : M.Num) (Z : M.Str) :
    Eval M (push x (injEnv m a b)) (fun _=>Z) injectedBit ↔
    ∃ t v r,M.le t (M.add a b)∧strict M v m∧M.le r m∧x=M.add (M.mul t m) v∧
      Residue M m a t r∧row M m r v Z := by
  simp only [injectedBit,residueF,NativeFormula.and,NativeFormula.or,le,lt,eq,add,mul,succ,one,
    free,atRow,addr,bit,existsN,Eval,evalTerm,push,injEnv,if_true,if_false,
    show (1:Nat)≠0 by decide,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    Residue,row,strict,suc]
  constructor
  · rintro ⟨t,ht,v,hv,r,hr,hv',he,hRes,hB⟩
    exact ⟨t,v,r,ht,hv',hr,he,hRes,hB⟩
  · rintro ⟨t,v,r,ht,hv,hr,he,hRes,hB⟩
    exact ⟨t,ht,v,hv.1,r,hr,hv,he,hRes,hB⟩

include F B S
theorem injection_run_rows (m a b : M.Num) (Z : M.Str) :
    ∃ H : M.Str,M.le (M.length H) (M.mul (suc M (M.add a b)) m)∧
      ∀ t,M.le t (M.add a b)→∀ v,strict M v m→
        (row M m t v H↔∃ r,M.le r m∧Residue M m a t r∧row M m r v Z) := by
  obtain ⟨H,hL,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B injectedBit (injEnv m a b)
    (fun _=>Z) (M.mul (suc M (M.add a b)) m)
  refine ⟨H,hL,?_⟩
  intro t ht v hv
  unfold row at *
  rw [hBits _ (rect_inside_general F B S _ _ _ _ ht hv),injectedBit_sem]
  constructor
  · rintro ⟨t',v',r,ht',hv',hr,he,hRes,hB⟩
    obtain ⟨he1,he2⟩:=rect_unique_general F B S _ _ _ _ _ hv hv' he
    subst t';subst v'
    exact ⟨r,hr,hRes,hB⟩
  · rintro ⟨r,hr,hRes,hB⟩
    exact ⟨t,v,r,ht,hv,hr,rfl,hRes,hB⟩

theorem injection_total_DFA {m : M.Num} {Z : M.Str} (hinj : Injection M m Z) :
    ∃ s D0 D1 A,Valid M m s D0 D1 A∧
      ∀ a b,M.le a m→M.le b m→∃ H,
        PRun M m s a b D0 D1 H∧(Accept M m (M.add a b) A H↔a=b) := by
  obtain ⟨s,hs,hsB,_⟩:=hinj.1 M.zero (F.B9 _)
  obtain ⟨D0,hD0,ho0,hd0⟩:=cycle_matrix F B S hinj true
  obtain ⟨D1,hD1,ho1,hd1⟩:=cycle_matrix F B S hinj false
  obtain ⟨A,hA,hAb⟩:=cycle_accept (F:=F) (B:=B) (S:=S) (m:=m) (Z:=Z)
  refine ⟨s,D0,D1,A,⟨hs,hD0,hD1,hA,fun i hi=>⟨ho0 i hi,ho1 i hi⟩⟩,?_⟩
  intro a b ha hb
  obtain ⟨H,hH,hRows⟩:=injection_run_rows F B S m a b Z
  have hStart : row M m M.zero s H := (hRows _ (F.B9 _) _ hs).mpr
    ⟨M.zero,F.B9 _,residue_zero F B S m a,hsB⟩
  have hOH : ∀ t,M.le t (M.add a b)→OneHot M m t H := by
    intro t ht
    obtain ⟨r,hr,hRes⟩:=resid_total F B S m a b t ha hb ht
    obtain ⟨v,hv,hB,hUniq⟩:=hinj.1 r hr
    refine ⟨v,hv,(hRows t ht v hv).mpr ⟨r,hr,hRes,hB⟩,?_⟩
    intro w hw hwB
    obtain ⟨r',_,hRes',hB'⟩:=(hRows t ht w hw).mp hwB
    have he:=residue_unique F B S _ _ _ _ _ hRes' hRes
    subst r'
    exact hUniq _ hw hB'
  have hT : ∀ t,strict M t (M.add a b)→∀ u,strict M u m→∀ v,strict M v m→
      row M m t u H→row M m (suc M t) v H→
      (M.le a t→row M m u v D1)∧(¬M.le a t→row M m u v D0) := by
    intro t ht u hu v hv hU hV
    obtain ⟨r,hr,hR,hRb⟩:=(hRows _ ht.1 _ hu).mp hU
    obtain ⟨z,hz,hZ,hZb⟩:=(hRows _ (suc_le_of_strict F _ _ ht) _ hv).mp hV
    refine ⟨?_,?_⟩
    · intro hat
      exact (hd1 u v hu hv).mpr (Or.inl ⟨r,z,hr,hz,hRb,residue_down F B S _ _ _ _ _ hat hr hR hZ,hZb⟩)
    · intro hat
      have hta : strict M t a := ⟨(F.B10 _ _).resolve_right hat,fun h=>hat (h ▸ le_refl F _)⟩
      exact (hd0 u v hu hv).mpr (Or.inl ⟨r,z,hr,hz,hRb,residue_up F B S _ _ _ _ _ ha hta hR hZ,hZb⟩)
  refine ⟨H,⟨hH,hStart,hOH,hT⟩,?_⟩
  constructor
  · rintro ⟨v,hv,hvB,hvA⟩
    obtain ⟨r,hr,hRes,hRb⟩:=(hRows _ (le_refl F _) _ hv).mp hvB
    have he:=hinj.2 r M.zero v hr (F.B9 _) hv hRb ((hAb _ hv).mp hvA)
    exact (residue_end F B S _ _ _ _ ha hb hRes).mp he
  · intro hEq
    obtain ⟨r,hr,hRes⟩:=resid_total F B S m a b (M.add a b) ha hb (le_refl F _)
    have he: r=M.zero := (residue_end F B S _ _ _ _ ha hb hRes).mpr hEq
    subst r
    exact ⟨s,hs,(hRows _ (le_refl F _) _ hs).mpr ⟨M.zero,F.B9 _,hRes,hsB⟩,(hAb _ hs).mpr hsB⟩

theorem nfin_iff_php : NFin M↔PHP M := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨m,Z,hinj⟩:=not_php_injection F B S hn
    obtain ⟨s,D0,D1,A,hV,hAll⟩:=injection_total_DFA F B S hinj
    exact h ⟨m,s,D0,D1,A,hV,hAll⟩
  · exact php_implies_nfin F B S

#print axioms injectedBit_sem
#print axioms injection_run_rows
#print axioms injection_total_DFA
#print axioms nfin_iff_php
end
end PaperI.RelDFA
