import PaperIPumpingSpanSelector1076

namespace ATG.PaperIPumpingInterval1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingContextShift1075
variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem point_collision (k u v x y z:M.Num)(p q:Piece)(j j' a b c:M.Num)
    (gap:strict M (M.add (block M k u v x y z p).src (block M k u v x y z p).len)
      (block M k u v x y z q).src)
    (H:Point M k u v x y z p j a b)(H':Point M k u v x y z q j' a c):False:=by
  have h1:=(point_source A HV ss k u v x y z p j a b H).2
  have h2:=(point_source A HV ss k u v x y z q j' a c H').1
  exact gap.2 (A.B7 _ _ gap.1 (le_trans A HV ss _ _ _ h2 h1))

theorem prefix_suffix_gap (k u v x y z:M.Num)(hx:strict M M.zero x):
    strict M (M.add (block M k u v x y z .prefix).src (block M k u v x y z .prefix).len)
      (block M k u v x y z .suffix).src:=by
  simp only [block,zero_add A HV ss,last]
  have hh:=add_strict_left A HV ss M.zero x (M.add u v) hx
  rw [A.B3] at hh
  exact strict_le_trans A HV ss _ _ _ (le_strict_trans A HV ss _ _ _ (A.B8 _ _) hh) (A.B8 _ _)

theorem flank_gap (k u v x y z:M.Num)(hx:strict M M.zero x):
    strict M (M.add (block M k u v x y z .left).src (block M k u v x y z .left).len)
      (block M k u v x y z .right).src:=by
  have hh:=add_strict_left A HV ss M.zero x (M.add u v) hx
  rw [A.B3] at hh
  exact hh

theorem triple_unique (k u v x y z:M.Num)(p q:Piece)(j r a h a' h' a'' h'':M.Num)
    (gap:strict M (M.add (block M k u v x y z p).src (block M k u v x y z p).len)
      (block M k u v x y z q).src)
    (H:SpanMap M k u v x y z p p j j a h a' h' ∨ SpanMap M k u v x y z q q r r a h a' h' ∨
      SpanMap M k u v x y z p q j r a h a' h')
    (H':SpanMap M k u v x y z p p j j a h a'' h'' ∨ SpanMap M k u v x y z q q r r a h a'' h'' ∨
      SpanMap M k u v x y z p q j r a h a'' h''):
    a'=a''∧h'=h'':=by
  rcases H with H|H|H <;> rcases H' with H'|H'|H'
  · exact ⟨point_unique A HV ss _ _ _ _ _ _ _ _ _ _ _ H.1 H'.1,point_unique A HV ss _ _ _ _ _ _ _ _ _ _ _ H.2 H'.2⟩
  · exact False.elim (point_collision A HV ss _ _ _ _ _ _ _ _ _ _ _ _ _ gap H.1 H'.1)
  · exact False.elim (point_collision A HV ss _ _ _ _ _ _ _ _ _ _ _ _ _ gap H.2 H'.2)
  · exact False.elim (point_collision A HV ss _ _ _ _ _ _ _ _ _ _ _ _ _ gap H'.1 H.1)
  · exact ⟨point_unique A HV ss _ _ _ _ _ _ _ _ _ _ _ H.1 H'.1,point_unique A HV ss _ _ _ _ _ _ _ _ _ _ _ H.2 H'.2⟩
  · exact False.elim (point_collision A HV ss _ _ _ _ _ _ _ _ _ _ _ _ _ gap H'.1 H.1)
  · exact False.elim (point_collision A HV ss _ _ _ _ _ _ _ _ _ _ _ _ _ gap H'.2 H.2)
  · exact False.elim (point_collision A HV ss _ _ _ _ _ _ _ _ _ _ _ _ _ gap H.1 H'.1)
  · exact ⟨point_unique A HV ss _ _ _ _ _ _ _ _ _ _ _ H.1 H'.1,point_unique A HV ss _ _ _ _ _ _ _ _ _ _ _ H.2 H'.2⟩

theorem placement_unique (k u v x y z tag j a h a' h' a'' h'':M.Num)
    (hx:strict M M.zero x)
    (H:Placement M k u v x y z tag j a h a' h')
    (H':Placement M k u v x y z tag j a h a'' h''):a'=a''∧h'=h'':=by
  have h01:M.zero≠M.one:=(one_positive A HV ss).2
  have h02:M.zero≠nv M 2:=(nv_strict A 0 2 (by decide)).2
  have h12:M.one≠nv M 2:=by rw [←nv_one A HV ss]; exact (nv_strict A 1 2 (by decide)).2
  rcases H with ⟨h0,H⟩|⟨h1,r,hr,he,H⟩|⟨h2,H⟩ <;>
    rcases H' with ⟨h0',H'⟩|⟨h1',r',hr',he',H'⟩|⟨h2',H'⟩
  · exact triple_unique A HV ss _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (prefix_suffix_gap A HV ss _ _ _ _ _ _ hx) H H'
  · exact False.elim (h01 (h0.symm.trans h1'))
  · exact False.elim (h02 (h0.symm.trans h2'))
  · exact False.elim (h01 (h0'.symm.trans h1))
  · have hrEq:=add_cancel_left A HV ss (suc M j) r r' (he.symm.trans he')
    subst r'
    exact triple_unique A HV ss _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (flank_gap A HV ss _ _ _ _ _ _ hx) H H'
  · exact False.elim (h12 (h1.symm.trans h2'))
  · exact False.elim (h02 (h0'.symm.trans h2))
  · exact False.elim (h12 (h1'.symm.trans h2))
  · exact ⟨point_unique A HV ss _ _ _ _ _ _ _ _ _ _ _ H.1 H'.1,point_unique A HV ss _ _ _ _ _ _ _ _ _ _ _ H.2 H'.2⟩

theorem placement_bounds (k u v x y z tag j a h a' h':M.Num)
    (hx:strict M M.zero x)(hi:strict M a h)(H:Placement M k u v x y z tag j a h a' h'):
    strict M a' h'∧M.le h' (RepLength M k u v x y z):=by
  rcases H with ⟨_,H|H|H⟩|⟨_,r,_,_,H|H|H⟩|⟨_,H⟩
  · exact ⟨same_piece_span A HV ss _ _ _ _ _ _ _ _ _ _ _ _ H hi,point_bounded A HV ss _ _ _ _ _ _ _ _ _ _ H.2⟩
  · exact ⟨same_piece_span A HV ss _ _ _ _ _ _ _ _ _ _ _ _ H hi,point_bounded A HV ss _ _ _ _ _ _ _ _ _ _ H.2⟩
  · exact ⟨prefix_to_suffix_strict A HV ss _ _ _ _ _ _ _ _ _ _ hx H,point_bounded A HV ss _ _ _ _ _ _ _ _ _ _ H.2⟩
  · exact ⟨same_piece_span A HV ss _ _ _ _ _ _ _ _ _ _ _ _ H hi,point_bounded A HV ss _ _ _ _ _ _ _ _ _ _ H.2⟩
  · exact ⟨same_piece_span A HV ss _ _ _ _ _ _ _ _ _ _ _ _ H hi,point_bounded A HV ss _ _ _ _ _ _ _ _ _ _ H.2⟩
  · exact ⟨left_to_right_strict A HV ss _ _ _ _ _ _ _ _ _ _ _ _ hx H,point_bounded A HV ss _ _ _ _ _ _ _ _ _ _ H.2⟩
  · exact ⟨same_piece_span A HV ss _ _ _ _ _ _ _ _ _ _ _ _ H hi,point_bounded A HV ss _ _ _ _ _ _ _ _ _ _ H.2⟩

#print axioms prefix_suffix_gap
#print axioms flank_gap
#print axioms triple_unique
#print axioms placement_unique
#print axioms placement_bounds
end ATG.PaperIPumpingInterval1076
