import PaperIDFARect
import PaperIDFACycle
import PaperIIIV0Mod
import PaperIIIModTheory

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
noncomputable section
set_option maxHeartbeats 3000000

def wrapEdgeFormula (b : Bool) : Formula :=
  if b then (cycleUpF (free 2) (free 0) (free 1)) 0 else (eq (free 1) (free 0)) 0

def WrapEdge (M : Model) (h u v : M.Num) (b : Bool) : Prop :=
  if b then CycleUp M h u v else v=u

theorem wrap_edge_sem (M : Model) (h u v : M.Num) (s : SEnv M) (b : Bool) :
    Eval M (rectEnv u v (fun _=>h)) s (wrapEdgeFormula b)↔WrapEdge M h u v b := by
  cases b <;> rfl

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem wrap_matrix (h : M.Num) (b : Bool) :
    ∃ E : M.Str,M.le (M.length E) (M.mul (suc M h) (suc M h))∧
      (∀ u,strict M u (suc M h)→OneHot M (suc M h) u E)∧
      ∀ u v,strict M u (suc M h)→strict M v (suc M h)→
      (row M (suc M h) u v E↔WrapEdge M h u v b) := by
  obtain ⟨E,hL,hRows⟩:=rect_emit F B S (suc M h) (suc M h) (fun _=>h) S (wrapEdgeFormula b)
  have hEq : ∀ u v,strict M u (suc M h)→strict M v (suc M h)→
      (row M (suc M h) u v E↔WrapEdge M h u v b) := by
    intro u v hu hv;rw [hRows _ _ hu hv,wrap_edge_sem]
  refine ⟨E,hL,?_,hEq⟩
  intro u hu
  cases b
  · exact ⟨u,hu,(hEq _ _ hu hu).mpr rfl,fun v hv hV=>(hEq _ _ hu hv).mp hV⟩
  · obtain ⟨v,hv,hE,hU⟩:=cycleUp_total F B S h u ((F.B11 _ _).mpr hu)
    refine ⟨v,(F.B11 _ _).mp hv,(hEq _ _ hu ((F.B11 _ _).mp hv)).mpr hE,?_⟩
    intro w hw hW
    exact hU w ((F.B11 _ _).mpr hw) ((hEq _ _ hu hw).mp hW)

theorem mark_record (A : M.Num) (C : M.Str) :
    ∃ Z : M.Str,M.length Z=suc M A∧M.bit A Z∧
      ∀ i,strict M i A→(M.bit i Z↔M.bit i C) := by
  let p:Formula:=.or (.eq (.var 0) (.var 1)) (.bit (.var 0) 0)
  obtain ⟨Z,hL,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B p
    (fun _=>A) (fun _=>C) (suc M A)
  have hM:M.bit A Z := (hBits A ((F.B11 _ _).mp (le_refl F _))).mpr (Or.inl rfl)
  have hLen : M.length Z=suc M A := F.B7 _ _ hL (suc_le_of_strict F _ _ (F.L1 _ _ hM))
  refine ⟨Z,hLen,hM,?_⟩
  intro i hi
  have hI:=hBits i (strict_le_trans F B S _ _ _ hi (F.B8 _ _))
  exact hI.trans ⟨fun h=>h.resolve_left hi.2,Or.inr⟩

theorem run_implies_modsem (R : RUN M) (q : Nat) (hq:0<q) (r : M.Num) (X : M.Str) :
    ∃ Z,ModSem M q r X Z := by
  let h:=nv M (q-1)
  let m:=nv M q
  have hm:suc M h=m := by
    unfold h m
    have he:q-1+1=q := by omega
    rw [←nv_suc,he]
  obtain ⟨D0,hL0,hR0,hE0⟩:=wrap_matrix F B S h false
  obtain ⟨D1,hL1,hR1,hE1⟩:=wrap_matrix F B S h true
  obtain ⟨A,hA,_⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B .falsum (fun _=>r) S M.zero
  obtain ⟨Y,hY,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B (.bit (.var 0) 0)
    (fun _=>r) (fun _=>X) r
  have hV:Valid M (suc M h) M.zero D0 D1 A :=
    ⟨⟨F.B9 _,(F.B1 _).symm⟩,hL0,hL1,le_trans F B S _ _ _ hA (F.B9 _),fun u hu=>⟨hR0 u hu,hR1 u hu⟩⟩
  obtain ⟨C,HC⟩:=R _ _ _ _ _ hV r Y hY
  obtain ⟨Z,hLen,hMark,hZ⟩:=mark_record F B S (area M r q) C
  have hRow : ∀ i,M.le i r→∀ a,a<q→
      (M.bit (index M i q a) Z↔row M (suc M h) i (nv M a) C) := by
    intro i hi a ha
    have hBound:=rect_inside_general F B S i r (nv M a) m hi (nv_strict F a q ha)
    have H:=hZ (index M i q a) hBound
    rw [H]
    unfold index row
    rw [hm]
  refine ⟨Z,hLen,hMark,?_,?_,?_⟩
  · exact (hRow _ (F.B9 _) _ hq).mpr HC.2.1
  · intro i hi
    obtain ⟨a,ha,hB,hU⟩:=HC.2.2.1 i hi
    rw [hm] at ha
    obtain ⟨a',ha',he⟩:=numeral_strict_exhaust F a q ha
    subst a
    refine ⟨a',ha',?_⟩
    intro z hz
    rw [hRow i hi z hz]
    have hA:strict M (nv M a') (suc M h) := by rw [hm];exact nv_strict F _ _ ha'
    have hZ':strict M (nv M z) (suc M h) := by rw [hm];exact nv_strict F _ _ hz
    have he:=oneHot_row_iff (HC.2.2.1 i hi) hA hB _ hZ'
    exact he.trans ⟨fun H=>(numeral_eq F z a').mp H |>.symm,fun H=>(numeral_eq F z a').mpr H.symm⟩
  · intro i hi a ha b hb hA hB
    have ha':strict M (nv M a) (suc M h) := by rw [hm];exact nv_strict F _ _ ha
    have hb':strict M (nv M b) (suc M h) := by rw [hm];exact nv_strict F _ _ hb
    have h1:row M (suc M h) i (nv M a) C := (hRow _ hi.1 _ ha).mp hA
    have h2:row M (suc M h) (suc M i) (nv M b) C := (hRow _ (suc_le_of_strict F _ _ hi) _ hb).mp hB
    have hT:=HC.2.2.2 i hi _ ha' _ hb' h1 h2
    have hYeq:=hBits i hi
    refine ⟨?_,?_⟩
    · intro hX
      have hE:CycleUp M h (nv M a) (nv M b) := (hE1 _ _ ha' hb').mp (hT.1 (hYeq.mpr hX))
      rcases hE with ⟨he,hb0⟩|⟨hLt,he⟩
      · have e:a=q-1 := (numeral_eq F _ _).mp he
        have hB0:b=0 := (numeral_eq F _ _).mp hb0
        rw [e,show q-1+1=q by omega,Nat.mod_self,hB0]
      · have haL:a<q-1 := (numeral_lt F _ _).mp hLt
        have e:b=a+1 := (numeral_eq F _ _).mp he
        rw [Nat.mod_eq_of_lt (by omega),e]
    · intro hX
      exact (numeral_eq F _ _).mp ((hE0 _ _ ha' hb').mp (hT.2 (fun hh=>hX (hYeq.mp hh))))

omit F B S in
theorem run_implies_mod (M : Model) (B : Satisfies M V0.Axiom) (R : RUN M) (q : Nat) (hq:0<q)
    (n : NEnv M) (s : SEnv M) : Holds M n s (ATGPaperIIIModTheory.MOD q) := by
  let F:=basic_facts M B s
  obtain ⟨Z,hZ⟩:=run_implies_modsem F B s R q hq (n 0) (s 0)
  refine ⟨Z,?_⟩
  change Eval M n (push Z s) (ATGPaperIIIModTheory.modMatrix q)
  unfold ATGPaperIIIModTheory.modMatrix
  rw [eval_subBound]
  exact (mod_semantics F q hq _ _).mpr hZ

#print axioms wrap_edge_sem
#print axioms wrap_matrix
#print axioms mark_record
#print axioms run_implies_modsem
#print axioms run_implies_mod
end
end PaperI.RelDFA
