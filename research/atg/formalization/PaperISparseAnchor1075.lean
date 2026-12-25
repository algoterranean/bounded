import PaperISparseCutSuccess1074

/-! The actual arithmetic-initial cut used by the sparse model is exactly
the manuscript's polynomial-in-|A| cut, not just an unrelated smaller
submodel. The chosen coordinate A_(J_i) has unbounded code length,
retained polynomial size, and its length polynomially dominates the
existing i+2 anchor. -/
namespace PaperI.SparseAnchor1075
open PaperI.Native PaperI.SparseCounterCode1072 PaperI.SparseHorizon1073
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.PowerGrammarHorizon ATG.GrammarCut Filter
noncomputable section

def anchorLength (s i:Nat):Nat:=(marked s (depth i)).length

def APoly (s:Nat)(x:M):Prop:=
  ∃ d:Nat,leM x (ofSeq (fun i=>(anchorLength s i+2)^d))

theorem anchor_lower (s i:Nat):i+2≤anchorLength s i:=by
  unfold anchorLength
  rw [marked_size]
  have h: i+2≤q (depth i):=by
    unfold q depth
    nlinarith
  omega

theorem anchor_nonstandard (s m:Nat):
    ∀ᶠ i in (U:Filter Nat),m<anchorLength s i:=
  (eventually_above m).mono fun i hi=>by have h:=anchor_lower s i;omega

theorem anchor_retained (s:Nat):Poly (ofSeq (fun i=>anchorLength s i)):=code_retained s

theorem anchor_cut_eq (s:Nat)(x:M):Poly x↔APoly s x:=by
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d,leM_trans hd ?_⟩
    exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun i=>
      Nat.pow_le_pow_left (by have h:=anchor_lower s i;omega) d)
  · rintro ⟨d,hd⟩
    have hb:Poly (ofSeq fun i=>anchorLength s i+2):=
      poly_add_seq _ _ (anchor_retained s) (std_poly 2)
    exact poly_initial (poly_pow_seq _ hb d) hd

theorem anchor_string_cut_eq (s:Nat)(X:S):Poly (Len X)↔APoly s (Len X):=anchor_cut_eq s _

theorem anchor_clock_cut_eq (s:Nat)(F:Nat→Bits)(hF:APoly s (ofSeq fun i=>(F i).length)):
    APoly s (ofSeq fun i=>clock s (F i).length):=
  (anchor_cut_eq s _).mp (clock_retained s F ((anchor_cut_eq s _).mpr hF))

theorem anchor_history_cut_eq (s:Nat)(F:Nat→Bits)(hF:APoly s (ofSeq fun i=>(F i).length)):
    APoly s (Len (ofStrings fun i=>history (nativeCode s (depth i)) (F i) (clock s (F i).length))):=
  (anchor_cut_eq s _).mp (sparse_history_retained s F ((anchor_cut_eq s _).mpr hF))

#print axioms anchor_lower
#print axioms anchor_nonstandard
#print axioms anchor_retained
#print axioms anchor_cut_eq
#print axioms anchor_string_cut_eq
#print axioms anchor_clock_cut_eq
#print axioms anchor_history_cut_eq
end
end PaperI.SparseAnchor1075
