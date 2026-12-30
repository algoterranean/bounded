import FixedRecord
namespace ATG.PaperII.ThresholdPad2726
open PCMEnum PCMSizeSynthesis

def PB (f:Nat→Nat):Prop := ∃ k,∀ B≥2,f B≤B^k

theorem pb_const (c:Nat):PB (fun _=>c):=by
  refine ⟨c,?_⟩
  intro B hB
  have hc:c≤2^c:=by
    induction c with
    | zero=>decide
    | succ n ih=>rw [Nat.pow_succ]; have hp:0<2^n:=Nat.pow_pos (by decide);omega
  exact Nat.le_trans hc (Nat.pow_le_pow_left hB c)

theorem pb_id:PB (fun B=>B):=⟨1,fun B _=>by simp⟩

theorem pb_add {f g:Nat→Nat}(hf:PB f)(hg:PB g):PB (fun B=>f B+g B):=by
  obtain ⟨a,ha⟩:=hf
  obtain ⟨b,hb⟩:=hg
  refine ⟨max a b+1,?_⟩
  intro B hB
  have hx: f B≤B^(max a b):=Nat.le_trans (ha B hB) (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  have hy: g B≤B^(max a b):=Nat.le_trans (hb B hB) (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
  rw [Nat.pow_succ]
  exact Nat.le_trans (show f B+g B≤B^(max a b)*2 by omega) (Nat.mul_le_mul_left _ hB)

theorem pb_mul {f g:Nat→Nat}(hf:PB f)(hg:PB g):PB (fun B=>f B*g B):=by
  obtain ⟨a,ha⟩:=hf
  obtain ⟨b,hb⟩:=hg
  refine ⟨a+b,?_⟩
  intro B hB
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (ha B hB) (hb B hB)

theorem pb_pow {f:Nat→Nat}(hf:PB f)(d:Nat):PB (fun B=>f B^d):=by
  obtain ⟨a,ha⟩:=hf
  refine ⟨a*d,?_⟩
  intro B hB
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (ha B hB) d

theorem pb_certBudget (A D:Nat)(I:Nat→Nat)(hI:PB I):
    PB (fun B=>certBudget A (I B) D):=by
  let t:=fun B=>(I B+1)^D
  have ht:PB t:=pb_pow (pb_add hI (pb_const 1)) D
  have h1:PB (fun B=>t B+D):=pb_add ht (pb_const D)
  have hsum:PB (fun B=>A+I B+t B+4):=pb_add (pb_add (pb_add (pb_const A) hI) ht) (pb_const 4)
  have h2:PB (fun B=>21*(A+I B+t B+4)^2):=pb_mul (pb_const 21) (pb_pow hsum 2)
  have h3:PB (fun B=>2*(D+1)*(t B+2)+2*(D+1)+1):=
    pb_add (pb_add (pb_mul (pb_const (2*(D+1))) (pb_add ht (pb_const 2))) (pb_const (2*(D+1)))) (pb_const 1)
  exact pb_add (pb_mul (pb_const 2) (pb_add (pb_add h1 h2) h3)) (pb_const 9)

def proofBudget (B k:Nat):Nat := (24*B)^k
def exteriorBudget (A D k B:Nat):Nat :=
  2*(proofBudget B k+certBudget A (2*(B+proofBudget B k)+7) D)+5

theorem exteriorBudget_poly (A D k:Nat):PB (exteriorBudget A D k):=by
  have hq:PB (fun B=>proofBudget B k):=pb_pow (pb_mul (pb_const 24) pb_id) k
  have hI:PB (fun B=>2*(B+proofBudget B k)+7):=
    pb_add (pb_mul (pb_const 2) (pb_add pb_id hq)) (pb_const 7)
  exact pb_add (pb_mul (pb_const 2) (pb_add hq (pb_certBudget A D _ hI))) (pb_const 5)

/-- One fixed external exponent depends only on actual fixed code,
clock degree, and proof-size degree, never on represented p or F. -/
theorem fixed_exterior_record (r:Routine)(k:Nat):
    ∃ K,∀ (p:Word)(f:CNF)(q:Word),
      q.length≤((encodeCNF f).length+24*(p.length+1)+2)^k →
      (record r p (encodeCNF f) q).length≤(p.length+(encodeCNF f).length+2)^K := by
  obtain ⟨K,hK⟩:=exteriorBudget_poly r.code.length r.degree k
  refine ⟨K,?_⟩
  intro p f q hq
  let B:=p.length+(encodeCNF f).length+2
  have hB:2≤B:=by simp [B]
  have hq':q.length≤proofBudget B k :=
    Nat.le_trans hq (Nat.pow_le_pow_left (by simp [B];omega) k)
  have hI:(input p (encodeCNF f) q).length≤2*(B+proofBudget B k)+7 :=by
    rw [input_length]; have he:B=p.length+(encodeCNF f).length+2:=rfl;omega
  have hc:=record_budget r p (encodeCNF f) q r.code.length (2*(B+proofBudget B k)+7)
    r.degree (Nat.le_refl _) hI (Nat.le_refl _)
  have hcb:(record r p (encodeCNF f) q).length≤exteriorBudget r.code.length r.degree k B:=by
    unfold exteriorBudget;omega
  exact Nat.le_trans hcb (hK B hB)

#print axioms pb_const
#print axioms pb_add
#print axioms pb_mul
#print axioms pb_pow
#print axioms pb_certBudget
#print axioms exteriorBudget_poly
#print axioms fixed_exterior_record
end ATG.PaperII.ThresholdPad2726
