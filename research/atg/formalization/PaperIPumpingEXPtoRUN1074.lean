import PaperIPumpingEXPtoTV1074
import PaperIDFACountPHP
namespace ATG.PaperIPumpingNumericCode1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedResourcePrograms PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def runEdgeFormula : Formula :=
  (existsN (free 2) fun z=>existsN (free 1) fun u=>existsN (free 1) fun v=>
    PaperI.NativeFormula.and (lt u (free 1)) (PaperI.NativeFormula.and (lt v (free 1))
      (PaperI.NativeFormula.and (eq (free 0) (pairE (pairE z u) v))
        (PaperI.NativeFormula.or (PaperI.NativeFormula.and (bit z 2) (atRow (free 1) u v 1))
          (PaperI.NativeFormula.and (PaperI.NativeFormula.not (bit z 2)) (atRow (free 1) u v 0)))))) 0

def runBitFormula : Formula := bit (pairE (free 0) (free 1)) 0 0
def runInitFormula : Formula := eq (free 0) (free 1) 0

theorem run_edge_sem (M : Model) (k m h : M.Num) (D0 D1 X : M.Str) :
    Eval M (push k (pairEnv m h)) (push D0 (pairEnv D1 X)) runEdgeFormula↔
    ∃ z u v,M.le z h∧strict M u m∧strict M v m∧k=pairM M (pairM M z u) v∧
      ((M.bit z X∧row M m u v D1)∨(¬M.bit z X∧row M m u v D0)) := by
  simp only [runEdgeFormula,existsN,PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,lt,eq,bit,
    atRow,addr,free,pairE,pairT_model,add,mul,Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,row,strict]
  grind

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S

theorem run_edge_build (m h : M.Num) (D0 D1 X : M.Str) :
    ∃ E : M.Str,∀ z u v,M.le z h→strict M u m→strict M v m→
      (M.bit (pairM M (pairM M z u) v) E↔
       ((M.bit z X∧row M m u v D1)∨(¬M.bit z X∧row M m u v D0))) := by
  obtain ⟨E,_,hBits⟩:=comprehension_of_satisfies M HV runEdgeFormula (pairEnv m h) (push D0 (pairEnv D1 X))
    (suc M (pairM M (pairM M h m) m))
  refine ⟨E,?_⟩
  intro z u v hz hu hv
  rw [hBits _ ((F.B11 _ _).mp (pairM_mono F HV S _ _ _ _ (pairM_mono F HV S _ _ _ _ hz hu.1) hv.1)),run_edge_sem]
  constructor
  · rintro ⟨j,a,b,hj,ha,hb,he,H⟩
    obtain ⟨h1,h2⟩:=pairM_injective F HV S _ _ _ _ he
    obtain ⟨h3,h4⟩:=pairM_injective F HV S _ _ _ _ h1
    subst j;subst a;subst b;exact H
  · exact fun H=>⟨z,u,v,hz,hu,hv,rfl,H⟩

theorem mcvp_row_projection (m h : M.Num) (Y : M.Str) :
    ∃ U : M.Str,M.le (M.length U) (M.mul (suc M h) m)∧
      ∀ i r,M.le i h→strict M r m→(row M m i r U↔M.bit (pairM M i r) Y) := by
  obtain ⟨U,hL,hRows⟩:=rect_emit F HV S (suc M h) m (fun _=>m) (fun _=>Y) runBitFormula
  exact ⟨U,hL,fun i r hi hr=>hRows _ _ ((F.B11 _ _).mp hi) hr⟩

theorem projected_run {m a h : M.Num} {D0 D1 A X E G I Y U : M.Str}
    (V:Valid M m a D0 D1 A)
    (hL:M.le (M.length U) (M.mul (suc M h) m))
    (hInit:∀ x,strict M x m→(M.bit x I↔x=a))
    (hGate:∀ i x,strict M i (suc M h)→strict M x m→¬M.bit (pairM M (suc M i) x) G)
    (hE:∀ z u v,M.le z h→strict M u m→strict M v m→
      (M.bit (pairM M (pairM M z u) v) E↔
       ((M.bit z X∧row M m u v D1)∨(¬M.bit z X∧row M m u v D0))))
    (H:MCVPView M m (suc M h) E G I Y)
    (hY:∀ i r,M.le i h→strict M r m→(row M m i r U↔M.bit (pairM M i r) Y)) :
    RunI M m a h D0 D1 U (fun i=>M.bit i X) := by
  have h0:∀ x,strict M x m→(row M m M.zero x U↔x=a):=by
    intro x hx
    exact (hY _ _ (F.B9 _) hx).trans ((H x hx M.zero ⟨F.B9 _,(F.B1 _).symm⟩).1.trans (hInit _ hx))
  have hStep:∀ i v,strict M i h→strict M v m→
      (row M m (suc M i) v U↔∃ u,strict M u m∧row M m i u U∧
        ((M.bit i X∧row M m u v D1)∨(¬M.bit i X∧row M m u v D0))) := by
    intro i v hi hv
    have hi':strict M i (suc M h):=(F.B11 _ _).mp hi.1
    rw [hY _ _ (suc_le_of_strict F _ _ hi) hv,(H _ hv _ hi').2]
    constructor
    · rintro (⟨hG,_⟩|⟨_,u,hu,hEdge,hB⟩)
      · exact False.elim (hGate _ _ hi' hv hG)
      · exact ⟨u,hu,(hY _ _ hi.1 hu).mpr hB,(hE _ _ _ hi.1 hu hv).mp hEdge⟩
    · rintro ⟨u,hu,hU,h⟩
      exact Or.inr ⟨hGate _ _ hi' hv,u,hu,(hE _ _ _ hi.1 hu hv).mpr h,(hY _ _ hi.1 hu).mp hU⟩
  have hOH:∀ i,M.le i h→OneHot M m i U := by
    intro i hi
    have H' := bounded_induction F HV (oneHotF (free 1) (free 0) 0 0) (fun _=>m) (fun _=>U) i
      (by
        change ∃ r,M.le r m∧strict M r m∧row M m M.zero r U∧_ 
        exact ⟨a,V.1.1,V.1,(h0 _ V.1).mpr rfl,fun v _ hv hV=>(h0 _ hv).mp hV⟩)
      (by
        intro j hj hIH
        change (∃ r,M.le r m∧strict M r m∧row M m j r U∧
          ∀ v,M.le v m→strict M v m→ row M m j v U→ v=r) at hIH
        obtain ⟨u,_,hu,hU,hUni⟩:=hIH
        have hj':strict M j h:=strict_le_trans F HV S _ _ _ hj hi
        by_cases hBit:M.bit j X
        · obtain ⟨v,hv,hV,hUnique⟩:=(V.2.2.2.2 _ hu).2
          change ∃ r,M.le r m∧strict M r m∧row M m (suc M j) r U∧_
          refine ⟨v,hv.1,hv,(hStep _ _ hj' hv).mpr ⟨u,hu,hU,Or.inl ⟨hBit,hV⟩⟩,?_⟩
          intro w _ hw hW
          obtain ⟨u',hu',hU',hD⟩:=(hStep _ _ hj' hw).mp hW
          have he:=hUni _ hu'.1 hu' hU';subst u'
          exact hUnique _ hw ((hD.resolve_right (fun H=>H.1 hBit)).2)
        · obtain ⟨v,hv,hV,hUnique⟩:=(V.2.2.2.2 _ hu).1
          change ∃ r,M.le r m∧strict M r m∧row M m (suc M j) r U∧_
          refine ⟨v,hv.1,hv,(hStep _ _ hj' hv).mpr ⟨u,hu,hU,Or.inr ⟨hBit,hV⟩⟩,?_⟩
          intro w _ hw hW
          obtain ⟨u',hu',hU',hD⟩:=(hStep _ _ hj' hw).mp hW
          have he:=hUni _ hu'.1 hu' hU';subst u'
          exact hUnique _ hw ((hD.resolve_left (fun H=>hBit H.1)).2))
    change ∃ r,M.le r m∧strict M r m∧row M m i r U∧
          ∀ v,M.le v m→strict M v m→ row M m i v U→ v=r at H'
    obtain ⟨r,_,hr,hR,hUni⟩:=H'
    exact ⟨r,hr,hR,fun v hv hV=>hUni _ hv.1 hv hV⟩
  refine ⟨hL,(h0 _ V.1).mpr rfl,hOH,?_⟩
  intro i hi u hu v hv hU hV
  obtain ⟨w,hw,hW,hD⟩:=(hStep _ _ hi hv).mp hV
  have he:=oneHot_equal (hOH _ hi.1) hw hu hW hU
  subst w
  exact ⟨fun h=>(hD.resolve_right (fun H=>H.1 h)).2,fun h=>(hD.resolve_left (fun H=>h H.1)).2⟩

#print axioms run_edge_sem
#print axioms run_edge_build
#print axioms mcvp_row_projection
#print axioms projected_run
end
end ATG.PaperIPumpingNumericCode1074
