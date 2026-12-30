import AllAlias3014
import NumericD3014
namespace A3014
open ATG.BinaryPVFormation ATG.BinaryPVFOL
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.SourceFiniteEnv
open A3006 ATG.PaperII.SaturatedSourceHull
noncomputable section
set_option maxHeartbeats 1000000

def qNumerical (x:Args 5):Nat:=if numericQ (x 0) (x 1) (x 2) (x 3) (x 4) then 1 else 0

theorem constZero (U:Large Bits)(g:Nat→Routine)(hg:ATG.PaperII.SourceMarkerClosure.Covers g):
    BRep U g (fun _=>0):=by
  change Represented U g (fun _=>(0:Nat).bits)
  rw [Nat.zero_bits]
  exact const_rep U g hg []

theorem constOne (U:Large Bits)(g:Nat→Routine)(hg:ATG.PaperII.SourceMarkerClosure.Covers g):
    BRep U g (fun _=>1):=by
  change Represented U g (fun _=>(1:Nat).bits)
  rw [Nat.one_bits]
  exact const_rep U g hg [true]

def ModelD (U:Large Bits)(g:Nat→Routine)(hg:ATG.PaperII.SourceMarkerClosure.Covers g)
    (C:BClosed U g)(Q:Code 5):Prop:=
  ∃ E u:BCar U g,∀ F c:BCar U g,
    F≠bqrep (fun _=>0) (constZero U g hg) →
    ∃ z:BCar U g,(model U g C).func Q ![E,u,F,c,z]=
      bqrep (fun _=>1) (constOne U g hg)

theorem one_q_coord (U:Large Bits)(g:Nat→Routine)(hg:ATG.PaperII.SourceMarkerClosure.Covers g)
    (C:BClosed U g)(Q:Code 5)(hQ:∀ x,evalCode Q x=qNumerical x)
    (E u F c z:Bits→Nat)(hE:BRep U g E)(hu:BRep U g u)(hF:BRep U g F)(hc:BRep U g c)(hz:BRep U g z):
    (model U g C).func Q ![bqrep E hE,bqrep u hu,bqrep F hF,bqrep c hc,bqrep z hz]=
      bqrep (fun _=>1) (constOne U g hg) ↔
      U.mem (fun x=>numericQ (E x) (u x) (F x) (c x) (z x)=true):=by
  let r:Fin 5→Bits→Nat:=![E,u,F,c,z]
  have hr:∀ j,BRep U g (r j):=by intro j;fin_cases j <;> assumption
  have he:![bqrep E hE,bqrep u hu,bqrep F hF,bqrep c hc,bqrep z hz]=fun j=>bqrep (r j) (hr j):=by funext j;fin_cases j <;> rfl
  rw [he,func_coord,bqrep_eq]
  change U.mem (fun x=>evalCode Q (fun j=>r j x)=1) ↔ _
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hx
  · rw [hQ] at hx
    change (if numericQ (E x) (u x) (F x) (c x) (z x) then 1 else 0)=1 at hx
    cases hb:numericQ (E x) (u x) (F x) (c x) (z x) <;> simp_all
  · rw [hQ]
    change (if numericQ (E x) (u x) (F x) (c x) (z x) then 1 else 0)=1
    simp [hx]

theorem nonzero_guard (U:Large Bits)(g:Nat→Routine)(hg:ATG.PaperII.SourceMarkerClosure.Covers g)
    (F:Bits→Nat)(hF:BRep U g F):
    bqrep F hF≠bqrep (fun _=>0) (constZero U g hg) ↔ U.mem (fun x=>(F x).bits≠[]):=by
  rw [ne_eq,bqrep_eq]
  constructor
  · intro h
    apply U.mono _ (large_not h)
    intro x hx he
    have hh:=congrArg ATG.BinaryPVCut.decodeBits he
    rw [ATG.BinaryPVCut.decode_bits] at hh
    exact hx hh
  · intro h hh
    apply U.not_both hh
    exact U.mono (fun x hx he=>hx (by rw [he];exact Nat.zero_bits)) h

theorem numeric_model_iff (U:Large Bits)(g:Nat→Routine)(hg:ATG.PaperII.SourceMarkerClosure.Covers g)
    (C:BClosed U g)(Q:Code 5)(hQ:∀ x,evalCode Q x=qNumerical x):
    NumericD U g↔ModelD U g hg C Q:=by
  constructor
  · rintro ⟨E,u,hE,hu,h⟩
    refine ⟨bqrep E hE,bqrep u hu,?_⟩
    intro F c hf
    rw [←bchoose_eq F] at hf ⊢
    rw [←bchoose_eq c]
    obtain ⟨z,hz,hq⟩:=h (bchoose F) (bchoose c) (bchoose_rep F)
      ((nonzero_guard U g hg _ _).mp hf) (bchoose_rep c)
    exact ⟨bqrep z hz,(one_q_coord U g hg C Q hQ _ _ _ _ _ hE hu _ _ hz).mpr hq⟩
  · rintro ⟨E,u,h⟩
    rw [←bchoose_eq E,←bchoose_eq u] at h
    refine ⟨bchoose E,bchoose u,bchoose_rep E,bchoose_rep u,?_⟩
    intro F c hF hf hc
    obtain ⟨z,hz⟩:=h (bqrep F hF) (bqrep c hc) ((nonzero_guard U g hg F hF).mpr hf)
    rw [←bchoose_eq z] at hz
    exact ⟨bchoose z,bchoose_rep z,(one_q_coord U g hg C Q hQ _ _ _ _ _ _ _ hF hc _).mp hz⟩

theorem cobham_Q_model (U:Large Bits)(g:Nat→Routine)(hg:ATG.PaperII.SourceMarkerClosure.Covers g)
    (C:BClosed U g)(h:Cobham qNumerical):
    ∃ Q:Code 5,(∀ x,evalCode Q x=qNumerical x) ∧ (PackedTotal U g↔ModelD U g hg C Q):=by
  obtain ⟨Q,hQ⟩:=cobham_code h
  exact ⟨Q,hQ,(packed_numeric_iff U g hg).trans (numeric_model_iff U g hg C Q hQ)⟩

#print axioms one_q_coord
#print axioms nonzero_guard
#print axioms numeric_model_iff
#print axioms cobham_Q_model
end
end A3014
