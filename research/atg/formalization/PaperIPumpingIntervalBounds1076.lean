import PaperIPumpingInterval1076

namespace ATG.PaperIPumpingInterval1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIBitGuardModel
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingContextShift1075
open ATG.PaperIPumpingRebase1075 ATG.PaperIPumpingRepeatBlocks1075
variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem point_end (k u v x y z:M.Num)(p:Piece)(j a b:M.Num)
    (H:Point M k u v x y z p j a b):
    M.le b (endAt M (block M k u v x y z p)):=by
  let B:=block M k u v x y z p
  have h:= (point_target A HV ss k u v x y z p j a b H).2
  have hm:=mul_mono A HV ss (suc M j) B.copies B.len (suc_le_of_strict A _ _ H.1)
  have hM:=add_le_add_left A HV ss _ _ B.out hm
  rw [suc_mul A HV ss,←add_assoc A HV ss] at hM
  exact le_trans A HV ss _ _ _ h hM

theorem end_bound (k u v x y z:M.Num)(p:Piece):
    M.le (endAt M (block M k u v x y z p)) (RepLength M k u v x y z):=by
  cases p
  · simp [endAt,block,RepLength,one_mul A HV ss,zero_add A HV ss]
    exact le_trans A HV ss _ _ _ (A.B8 _ _) (le_trans A HV ss _ _ _ (A.B8 _ _) (le_trans A HV ss _ _ _ (A.B8 _ _) (A.B8 _ _)))
  · simp [endAt,block,RepLength]
    exact le_trans A HV ss _ _ _ (A.B8 _ _) (le_trans A HV ss _ _ _ (A.B8 _ _) (A.B8 _ _))
  · simp [endAt,block,RepLength,leftAt,one_mul A HV ss]
    exact le_trans A HV ss _ _ _ (A.B8 _ _) (A.B8 _ _)
  · simp [endAt,block,RepLength,leftAt]
    exact A.B8 _ _
  · simp [endAt,block,RepLength,rightAt,leftAt,one_mul A HV ss]
    exact le_refl A _

theorem point_bounded (k u v x y z:M.Num)(p:Piece)(j a b:M.Num)
    (H:Point M k u v x y z p j a b):M.le b (RepLength M k u v x y z) :=
  le_trans A HV ss _ _ _ (point_end A HV ss k u v x y z p j a b H)
    (end_bound A HV ss k u v x y z p)

theorem left_to_right_strict (k u v x y z j r i h i' h':M.Num)
    (hx:strict M M.zero x)
    (H:SpanMap M k u v x y z .left .right j r i h i' h'):
    strict M i' h':=by
  have hl:=point_end A HV ss k u v x y z .left j i i' H.1
  have hr: M.le (M.add (leftAt M u v k) x) h':=
    le_trans A HV ss _ _ _ (A.B8 _ _) (point_target A HV ss k u v x y z .right r h h' H.2).1
  have hh:=add_strict_left A HV ss M.zero x (leftAt M u v k) hx
  rw [A.B3] at hh
  exact strict_le_trans A HV ss _ _ _ (le_strict_trans A HV ss _ _ _ hl hh) hr

theorem prefix_to_suffix_strict (k u v x y z i h i' h':M.Num)
    (hx:strict M M.zero x)
    (H:SpanMap M k u v x y z .prefix .suffix M.zero M.zero i h i' h'):
    strict M i' h':=by
  have hl:=point_end A HV ss k u v x y z .prefix M.zero i i' H.1
  simp only [endAt,block,one_mul A HV ss,zero_add A HV ss] at hl
  have hll:M.le i' (leftAt M u v k):=
    le_trans A HV ss _ _ _ hl (A.B8 _ _)
  have hr:M.le (M.add (leftAt M u v k) x) h':=
    le_trans A HV ss _ _ _ (A.B8 _ _) (le_trans A HV ss _ _ _ (A.B8 _ _)
      (point_target A HV ss k u v x y z .suffix M.zero h h' H.2).1)
  have hh:=add_strict_left A HV ss M.zero x (leftAt M u v k) hx
  rw [A.B3] at hh
  exact strict_le_trans A HV ss _ _ _ (le_strict_trans A HV ss _ _ _ hll hh) hr

/-- A proper span containing the positive hole cannot be a terminal row. -/
theorem not_terminal_containing (a b i h:M.Num)(hi:strict M i h)(hl:M.le a i)
    (hh:M.le h b)(hp:a≠i∨b≠h):b≠suc M a:=by
  intro he
  have hs:=suc_le_of_strict A _ _ hi
  have ha:=suc_le_suc A a i hl
  have heq:suc M i=suc M a:=A.B7 _ _ (le_trans A HV ss _ _ _ hs (he ▸ hh)) ha
  have heA:i=a:= A.B7 _ _ (le_of_suc_le_suc A _ _ (heq ▸ le_refl A _)) hl
  have heB:h=b:=A.B7 _ _ hh (by rw [he,←heA];exact hs)
  exact hp.elim (fun h=>h heA.symm) (fun h=>h heB.symm)

#print axioms point_end
#print axioms end_bound
#print axioms point_bounded
#print axioms left_to_right_strict
#print axioms prefix_to_suffix_strict
#print axioms not_terminal_containing
end ATG.PaperIPumpingInterval1076
