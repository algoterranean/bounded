import Std
/-! Elementary Boolean/dual support facts for E1502's exact native raw
CNF constructor. No claim to end-to-end compiled native Gaussian code. -/
namespace ATG.PaperII.AffineTransport1502

def xorCNF (x y g:Bool):Bool:=
  (!x || !y || !g) && (x || y || !g) &&
  (x || !y || g) && (!x || y || g)

theorem xor_gate_exact (x y g:Bool):xorCNF x y g=true ↔ g=xor x y:=by
  cases x <;> cases y <;> cases g <;> decide

theorem guarded_clause (z c:Bool):(!z || c)=true ↔ (z=true→c=true):=by
  cases z <;> cases c <;> decide

def parity : List Bool→Bool
  | []=>false
  | a::as=>xor a (parity as)

theorem parity_has_true (xs:List Bool) (h:parity xs=true):true∈xs:=by
  induction xs with
  | nil=>contradiction
  | cons a as ih=>
    cases a
    · have ht:parity as=true:=by simpa [parity] using h
      exact List.mem_cons_of_mem _ (ih ht)
    · exact List.mem_cons_self

/-- A dual inconsistency witness annihilates all revealed columns.
Any genuine satisfying support with nonzero dual parity supplies an
omitted selected column on which the dual functional is one. -/
theorem dual_forces_omitted {α:Type} (xs:List α) (z B col:α→Bool)
    (hdual:∀ j∈xs,B j=true→col j=false)
    (hp:parity (xs.map (fun j=>z j && col j))=true):
    ∃ j∈xs,z j=true ∧ B j=false ∧ col j=true:=by
  obtain ⟨j,hj,hv⟩:=List.mem_map.mp (parity_has_true _ hp)
  obtain ⟨hz,hc⟩:=Bool.and_eq_true_iff.mp hv
  have hB:B j=false:=by
    cases h:B j
    · rfl
    · have hfalse:=hdual j hj h
      rw [hc] at hfalse
      contradiction
  exact ⟨j,hj,hz,hB,hc⟩

/-- Even without the dual, no support confined to B can pass a
sound negative affine test. -/
theorem negative_forces_omitted {α:Type} (xs:List α) (B:α→Bool)
    (Satisfies:(α→Bool)→Prop)
    (hno:∀ z,(∀ j∈xs,z j=true→B j=true)→¬Satisfies z)
    (z:α→Bool) (hz:Satisfies z):
    ∃ j∈xs,z j=true∧B j=false:=by
  classical
  apply Classical.byContradiction
  intro h
  apply hno z _ hz
  intro j hj hsel
  cases hb:B j
  · exact False.elim (h ⟨j,hj,hsel,hb⟩)
  · rfl

#print axioms xor_gate_exact
#print axioms dual_forces_omitted
#print axioms negative_forces_omitted
end ATG.PaperII.AffineTransport1502
