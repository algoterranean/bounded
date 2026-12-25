import PaperIDFASyntax

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom)
variable (S : SEnv M)

theorem oneHot_row_iff {m i : M.Num} {Z : M.Str}
    (H : OneHot M m i Z) {r : M.Num} (hr : strict M r m) (hb : row M m i r Z) :
    ∀ v,strict M v m→(row M m i v Z↔v=r) := by
  obtain ⟨z,hz,hbZ,hU⟩:=H
  have he:=hU r hr hb
  subst z
  intro v hv
  exact ⟨hU v hv,fun he=>he.symm ▸ hb⟩

theorem oneHot_equal {m i : M.Num} {Z : M.Str}
    (H : OneHot M m i Z) {u v : M.Num}
    (hu : strict M u m) (hv : strict M v m)
    (hU : row M m i u Z) (hV : row M m i v Z) : u=v :=
  ((oneHot_row_iff H hv hV) u hu).mp hU

def equalRowsFormula : Formula :=
  (all (free 1) fun r=>imp (lt r (free 1))
    (NativeFormula.iff (atRow (free 1) (free 0) r 0) (atRow (free 1) (free 0) r 1))) 0

theorem equalRows_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s equalRowsFormula ↔
    ∀ r,strict M r (n 1)→(row M (n 1) (n 0) r (s 0)↔row M (n 1) (n 0) r (s 1)) := by
  simp only [equalRowsFormula,all,imp,lt,free,NativeFormula.iff,NativeFormula.and,atRow,addr,bit,add,mul,
    Eval,evalTerm,push,row,strict]
  grind

include F B S
theorem run_unique {m s h : M.Num} {D0 D1 A H K : M.Str} {χ : M.Num→Prop}
    (hv : Valid M m s D0 D1 A) (hH : RunI M m s h D0 D1 H χ)
    (hK : RunI M m s h D0 D1 K χ) :
    ∀ t,M.le t h→∀ r,strict M r m→(row M m t r H↔row M m t r K) := by
  let n : NEnv M := fun _=>m
  let ss : SEnv M := pairEnv H K
  intro t ht
  have eqRows (i : M.Num) : Eval M (push i n) ss equalRowsFormula ↔
      ∀ r,strict M r m→(row M m i r H↔row M m i r K) := by
    rw [equalRows_sem]
    rfl
  apply (eqRows _).mp
  apply bounded_induction F B equalRowsFormula n ss t
  · apply (eqRows _).mpr
    intro r hr
    rw [oneHot_row_iff (hH.2.2.1 _ (F.B9 _)) hv.1 hH.2.1 r hr,
      oneHot_row_iff (hK.2.2.1 _ (F.B9 _)) hv.1 hK.2.1 r hr]
  · intro i hi hEq
    apply (eqRows _).mpr
    have hih : strict M i h := strict_le_trans F B S _ _ _ hi ht
    have hsih : M.le (suc M i) h := suc_le_of_strict F _ _ hih
    obtain ⟨u,hu,hUb,_⟩:=hH.2.2.1 i hih.1
    have hUk:=((eqRows _).mp hEq u hu).mp hUb
    obtain ⟨v,hv',hVb,_⟩:=hH.2.2.1 _ hsih
    obtain ⟨w,hw,hWb,_⟩:=hK.2.2.1 _ hsih
    have htransH:=hH.2.2.2 i hih u hu v hv' hUb hVb
    have htransK:=hK.2.2.2 i hih u hu w hw hUk hWb
    have hEqVW : v=w := by
      by_cases h : χ i
      · exact oneHot_equal (hv.2.2.2.2 u hu).2 hv' hw (htransH.1 h) (htransK.1 h)
      · exact oneHot_equal (hv.2.2.2.2 u hu).1 hv' hw (htransH.2 h) (htransK.2 h)
    subst w
    intro r hr
    rw [oneHot_row_iff (hH.2.2.1 _ hsih) hv' hVb r hr,
      oneHot_row_iff (hK.2.2.1 _ hsih) hv' hWb r hr]

omit S in
theorem acceptance_unique {m s h : M.Num} {D0 D1 A H K : M.Str} {χ : M.Num→Prop}
    (hv : Valid M m s D0 D1 A) (hH : RunI M m s h D0 D1 H χ)
    (hK : RunI M m s h D0 D1 K χ) :
    Accept M m h A H↔Accept M m h A K := by
  have h:=run_unique F B (fun _=>A) hv hH hK h (le_refl F h)
  unfold Accept
  constructor
  · rintro ⟨r,hr,hb,ha⟩; exact ⟨r,hr,(h r hr).mp hb,ha⟩
  · rintro ⟨r,hr,hb,ha⟩; exact ⟨r,hr,(h r hr).mpr hb,ha⟩

#print axioms oneHot_row_iff
#print axioms oneHot_equal
#print axioms equalRows_sem
#print axioms run_unique
#print axioms acceptance_unique
end
end PaperI.RelDFA
