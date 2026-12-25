import PaperIPumpingRepeatBlocks1075

/-! Exact bounded-arithmetic factorization of two genuinely nested
parse intervals. Subsequent shift laws use only represented arithmetic;
no subtraction operator or unrepresented sequence is introduced. -/
namespace ATG.PaperIPumpingFactor1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIPumpingLiteral1072
set_option maxHeartbeats 1000000

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem factor_from_nested (n p iO iI kI kO outer inner:M.Num)
    (h1:M.le iO iI)(h2:M.le kI kO)(h3:M.le kO n)
    (hOut:M.add iO outer=kO)(hIn:M.add iI inner=kI)
    (hSmall:strict M inner outer)(hBound:M.le outer p):
    ∃ u v x y z:M.Num,Factor M n p u v x y z∧
      u=iO∧M.add u v=iI∧x=inner∧M.add (M.add u v) x=kI∧
      M.add (M.add (M.add u v) x) y=kO∧M.add (M.add v x) y=outer:=by
  haveI : Std.Associative M.add := ⟨add_assoc A HV ss⟩
  haveI : Std.Commutative M.add := ⟨add_comm A HV ss⟩
  obtain ⟨v,hv⟩:=(le_difference A HV ss iO iI).mp h1
  obtain ⟨y,hy⟩:=(le_difference A HV ss kI kO).mp h2
  obtain ⟨z,hz⟩:=(le_difference A HV ss kO n).mp h3
  have hmid:M.add (M.add iO v) inner=kI:=by rw [hv,hIn]
  have hfull:M.add (M.add (M.add iO v) inner) y=kO:=by rw [hmid,hy]
  have hsum:M.add (M.add v inner) y=outer:=by
    apply add_cancel_left A HV ss iO
    calc
      M.add iO (M.add (M.add v inner) y)=M.add (M.add (M.add iO v) inner) y:=by ac_rfl
      _=kO:=hfull
      _=M.add iO outer:=hOut.symm
  have hpos:strict M M.zero (M.add v y):=by
    refine ⟨A.B9 _,?_⟩
    intro he
    have hv0:v=M.zero:=A.B7 _ _ (he ▸ A.B8 v y) (A.B9 _)
    have hy0:y=M.zero:=by
      rw [hv0,zero_add A HV ss] at he
      exact he.symm
    have heq:inner=outer:=by simpa [hv0,hy0,zero_add A HV ss,A.B3] using hsum
    exact hSmall.2 heq
  exact ⟨iO,v,inner,y,z,⟨by rw [hfull,hz],hpos,hsum.symm ▸ hBound⟩,
    rfl,hv,rfl,hmid,hfull,hsum⟩

theorem factor_from_strict_nesting (n p iO iI kI kO outer inner:M.Num)
    (h1:M.le iO iI)(h2:M.le kI kO)(h3:M.le kO n)
    (hOut:M.add iO outer=kO)(hIn:M.add iI inner=kI)
    (hProper:iO≠iI∨kI≠kO)(hBound:M.le outer p):
    ∃ u v x y z:M.Num,Factor M n p u v x y z∧
      u=iO∧M.add u v=iI∧x=inner∧M.add (M.add u v) x=kI∧
      M.add (M.add (M.add u v) x) y=kO∧M.add (M.add v x) y=outer:=by
  haveI : Std.Associative M.add := ⟨add_assoc A HV ss⟩
  haveI : Std.Commutative M.add := ⟨add_comm A HV ss⟩
  obtain ⟨v,hv⟩:=(le_difference A HV ss iO iI).mp h1
  obtain ⟨y,hy⟩:=(le_difference A HV ss kI kO).mp h2
  have hs:outer=M.add inner (M.add v y):=by
    apply add_cancel_left A HV ss iO
    calc
      M.add iO outer=kO:=hOut
      _=M.add kI y:=hy.symm
      _=M.add (M.add iI inner) y:=by rw [hIn]
      _=M.add (M.add iO v) (M.add inner y):=by rw [hv,add_assoc A HV ss]
      _=M.add iO (M.add inner (M.add v y)):=by ac_rfl
  have hpos:strict M M.zero (M.add v y):=by
    refine ⟨A.B9 _,?_⟩
    intro h
    have hv0:v=M.zero:=A.B7 _ _ (h ▸ A.B8 v y) (A.B9 _)
    have hy0:y=M.zero:=by rw [hv0,zero_add A HV ss] at h;exact h.symm
    rw [hv0,A.B3] at hv
    rw [hy0,A.B3] at hy
    exact hProper.elim (fun h=>h hv) (fun h=>h hy)
  have hh:=add_strict_left A HV ss M.zero (M.add v y) inner hpos
  rw [A.B3,←hs] at hh
  exact factor_from_nested A HV ss n p iO iI kI kO outer inner h1 h2 h3 hOut hIn hh hBound

theorem rep_length_grouped (k u v x y z:M.Num):
    RepLength M k u v x y z=M.add (M.add (M.add u x) z) (M.mul k (M.add v y)):=by
  haveI : Std.Associative M.add := ⟨add_assoc A HV ss⟩
  haveI : Std.Commutative M.add := ⟨add_comm A HV ss⟩
  unfold RepLength
  rw [mul_add A HV ss]
  ac_rfl

theorem rep_length_succ (n p k u v x y z:M.Num)(h:Factor M n p u v x y z):
    RepLength M (suc M k) u v x y z=M.add n (M.mul k (M.add v y)):=by
  haveI : Std.Associative M.add := ⟨add_assoc A HV ss⟩
  haveI : Std.Commutative M.add := ⟨add_comm A HV ss⟩
  rw [←h.1,rep_length_grouped A HV ss,suc_mul A HV ss]
  ac_rfl

theorem rep_length_zero (u v x y z:M.Num):
    RepLength M M.zero u v x y z=M.add (M.add u x) z:=by
  simp [rep_length_grouped A HV ss,zero_mul A HV ss,A.B3]

theorem rep_length_positive (k u v x y z:M.Num)(hx:strict M M.zero x):
    strict M M.zero (RepLength M k u v x y z):=by
  rw [rep_length_grouped A HV ss]
  have hl:M.le x (M.add u x):=by rw [add_comm A HV ss];exact A.B8 _ _
  exact strict_le_trans A HV ss _ _ _ hx (le_trans A HV ss _ _ _ hl
    (le_trans A HV ss _ _ _ (A.B8 _ _) (A.B8 _ _)))

#print axioms factor_from_nested
#print axioms factor_from_strict_nesting
#print axioms rep_length_grouped
#print axioms rep_length_succ
#print axioms rep_length_zero
#print axioms rep_length_positive
end ATG.PaperIPumpingFactor1075
