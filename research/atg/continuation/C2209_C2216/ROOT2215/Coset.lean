namespace ROOT2215
open Lean.Grind ROOT2207
variable {R:Type} [CommRing R]
def IdealClosed (I:R→Prop) : Prop :=
 I 0 ∧ (∀ a b,I a→I b→I (a+b)) ∧ (∀ a c,I a→I (c*a))
theorem linEval_ideal {W:Type} (I:R→Prop) (hI:IdealClosed I)
    (f:W→R) (cs:List (R×W)) (h:∀ z∈cs,I (f z.2)) :
    I (linEval f cs) := by
 induction cs with
 | nil => exact hI.1
 | cons z zs ih =>
   rcases z with ⟨c,w⟩
   change I (c*f w+linEval f zs)
   exact hI.2.1 _ _ (hI.2.2 _ _ (h (c,w) (by simp))) (ih (fun u hu=>h u (by simp [hu])))

theorem linEval_shift {W:Type} (f:W→R) (c:R) (cs:List (R×W)) :
    linEval (fun w=>f w-c) cs =
       linEval f cs-linEval (fun _=>1) cs*c := by
 induction cs with
 | nil => simp [linEval];grind
 | cons z zs ih =>
   rcases z with ⟨k,w⟩
   change k*(f w-c)+linEval (fun w=>f w-c) zs =
     (k*f w+linEval f zs)-(k*1+linEval (fun _=>1) zs)*c
   rw [ih];grind

def aug {W:Type} (v:W→Fin r→R) (w:W) : Fin (r+1)→R :=
 Fin.cases 1 (v w)
theorem mix_aug_head {W:Type} (v:W→Fin r→R) (cs:List (R×W)) :
    mix (aug v) cs 0=linEval (fun _=>1) cs := by
 induction cs with
 | nil => rfl
 | cons z zs ih =>
   rcases z with ⟨k,w⟩
   change k*1+mix (aug v) zs 0=k*1+linEval (fun _=>1) zs
   rw [ih]
theorem mix_aug_tail {W:Type} (v:W→Fin r→R) (cs:List (R×W)) (i:Fin r) :
    mix (aug v) cs i.succ=mix v cs i := by
 induction cs with
 | nil => rfl
 | cons z zs ih =>
   rcases z with ⟨k,w⟩
   change k*v w i+mix (aug v) zs i.succ=k*v w i+mix v zs i
   rw [ih]

theorem augmented_affine_span {W:Type} (v:W→Fin r→R) (w:W)
    (cs:List (R×W)) (he:aug v w=mix (aug v) cs) :
    linEval (fun _=>1) cs=1 ∧ v w=mix v cs := by
 constructor
 · have e:=congrFun he 0
   change 1=mix (aug v) cs 0 at e
   rw [mix_aug_head] at e
   exact e.symm
 · funext i
   have e:=congrFun he i.succ
   change v w i=mix (aug v) cs i.succ at e
   rw [mix_aug_tail] at e
   exact e

-- Row-specific ideal and baseline: all invalid columns may be nonzero
-- and need not lie in a common ideal across different rows.
theorem ideal_coset_actual_cover {W:Type} (u:Fin r→R) (v:W→Fin r→R)
    (I:R→Prop) (hI:IdealClosed I) (c:R) (S:List W) (Val:W→Prop)
    (sound:∀ w,¬I (dot r u (v w)-c)→Val w)
    (span:∀ w,∃ cs:List (R×W),(∀ z∈cs,z.2∈S) ∧ aug v w=mix (aug v) cs)
    (w:W) (hit:¬I (dot r u (v w)-c)) :
    ∃ x∈S,Val x := by
 classical
 by_cases hx:∃ x∈S,Val x
 · exact hx
 · obtain ⟨cs,hs,he⟩:=span w
   obtain ⟨coeff,aff⟩:=augmented_affine_span v w cs he
   have allI:∀ z∈cs,I (dot r u (v z.2)-c) := by
     intro z hz
     by_cases p:I (dot r u (v z.2)-c)
     · exact p
     · exact False.elim (hx ⟨z.2,hs z hz,sound z.2 p⟩)
   have hmem:=linEval_ideal I hI (fun z=>dot r u (v z)-c) cs allI
   rw [linEval_shift,coeff] at hmem
   rw [aff,dot_mix] at hit
   have e:1*c=c := by grind
   rw [e] at hmem
   exact False.elim (hit hmem)

-- Multiple places: a witness separating at any one place yields an actual
-- valid column in the union of the advice sets. No evaluator for that
-- separating row ideal/prime is needed at decision time.
theorem union_actual_cover {P W : Type} (S:P→List W) (places:List P)
    (hit:P→Prop) (Val:W→Prop)
    (localHit:∀ p,hit p→∃ w∈S p,Val w)
    (h:∃ p∈places,hit p) :
    ∃ p∈places,∃ w∈S p,Val w := by
 obtain ⟨p,hp,hx⟩:=h
 exact ⟨p,hp,localHit p hx⟩

theorem intrinsic_count_coset (t:Bool) :
    ((2+2*(if t then 1 else 0):Nat)%4≠2) = t := by
 cases t <;> decide
#print axioms linEval_ideal
#print axioms linEval_shift
#print axioms mix_aug_head
#print axioms mix_aug_tail
#print axioms augmented_affine_span
#print axioms ideal_coset_actual_cover
#print axioms union_actual_cover
#print axioms intrinsic_count_coset
end ROOT2215
