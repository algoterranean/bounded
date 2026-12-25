import PaperIPumpingFactor1075
import PaperIPumpingRepeatWord1075

/-! Literal arithmetic of the nested-span context copies. At copy j
there are r copies of the context still inside it, so k=j+1+r.
Its left flank shifts by j*v; its right flank shifts by
j*v+r*(v+y). These identities are valid for represented indices and
zero-length flank words. Actual bits are preserved by Repeat. -/
namespace ATG.PaperIPumpingContextShift1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIPumpingLiteral1072
set_option maxHeartbeats 1000000

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

def first (M:Model)(u v:M.Num):M.Num:=M.add u v
def mid (M:Model)(u v x:M.Num):M.Num:=M.add (M.add u v) x
def last (M:Model)(u v x y:M.Num):M.Num:=M.add (M.add (M.add u v) x) y

def leftAt (M:Model)(u v j:M.Num):M.Num:=M.add u (M.mul j v)
def rightAt (M:Model)(u v x y k r:M.Num):M.Num:=M.add (M.add (leftAt M u v k) x) (M.mul r y)
def shiftRight (M:Model)(v y j r:M.Num):M.Num:=M.add (M.mul j v) (M.mul r (M.add v y))

theorem copy_indices (k j r:M.Num)(hk:k=M.add (suc M j) r):
    strict M j k∧strict M r k:=by
  have hj:=((A.B11 _ _).mp (le_refl A j))
  have hR:=add_strict_left A HV ss M.zero (suc M j) r
    ⟨A.B9 _,fun h=>A.B1 _ h.symm⟩
  rw [A.B3,add_comm A HV ss r (suc M j),←hk] at hR
  exact ⟨strict_le_trans A HV ss _ _ _ hj (hk.symm ▸ A.B8 (suc M j) r),hR⟩

theorem copy_left_addr (u v j t:M.Num):
    M.add (leftAt M u v j) t=M.add (M.add u t) (M.mul j v):=by
  haveI : Std.Associative M.add := ⟨add_assoc A HV ss⟩
  haveI : Std.Commutative M.add := ⟨add_comm A HV ss⟩
  unfold leftAt
  ac_rfl

theorem copy_right_addr (u v x y k j r t:M.Num)(hk:k=M.add (suc M j) r):
    M.add (rightAt M u v x y k r) t=
      M.add (M.add (mid M u v x) t) (shiftRight M v y j r):=by
  haveI : Std.Associative M.add := ⟨add_assoc A HV ss⟩
  haveI : Std.Commutative M.add := ⟨add_comm A HV ss⟩
  unfold rightAt leftAt mid shiftRight
  rw [hk,add_mul A HV ss,suc_mul A HV ss,mul_add A HV ss]
  ac_rfl

theorem copy_left_next (u v j:M.Num):
    leftAt M u v (suc M j)=M.add (leftAt M u v j) v:=by
  unfold leftAt
  rw [suc_mul A HV ss,add_assoc A HV ss]

theorem copy_right_next (u v x y k r:M.Num):
    rightAt M u v x y k (suc M r)=M.add (rightAt M u v x y k r) y:=by
  unfold rightAt
  rw [suc_mul A HV ss]
  exact (add_assoc A HV ss _ _ _).symm

/-- For copy j, its enclosing interval ends after its own and the r
inner right flanks, and its hole interval ends before its own right
flank. The hole starts after its own left flank. -/
theorem copy_interval_span (u v x y k j r:M.Num)(hk:k=M.add (suc M j) r):
    M.add (leftAt M u v j) (M.add (M.add (M.mul (suc M r) v) x) (M.mul (suc M r) y)) =
      rightAt M u v x y k (suc M r)∧
    M.add (leftAt M u v (suc M j)) (M.add (M.add (M.mul r v) x) (M.mul r y)) =
      rightAt M u v x y k r:=by
  haveI : Std.Associative M.add := ⟨add_assoc A HV ss⟩
  haveI : Std.Commutative M.add := ⟨add_comm A HV ss⟩
  constructor
  · unfold rightAt leftAt
    rw [hk,add_mul A HV ss,suc_mul A HV ss j,suc_mul A HV ss r]
    ac_rfl
  · unfold rightAt leftAt
    rw [hk,add_mul A HV ss]
    ac_rfl

theorem middle_addr_succ (u v k t:M.Num):
    M.add (leftAt M u v (suc M k)) t=M.add (M.add (first M u v) t) (M.mul k v):=by
  haveI : Std.Associative M.add := ⟨add_assoc A HV ss⟩
  haveI : Std.Commutative M.add := ⟨add_comm A HV ss⟩
  unfold leftAt first
  rw [suc_mul A HV ss]
  ac_rfl

theorem suffix_addr_succ (u v x y k t:M.Num):
    M.add (rightAt M u v x y (suc M k) (suc M k)) t=
      M.add (M.add (last M u v x y) t) (M.mul k (M.add v y)):=by
  haveI : Std.Associative M.add := ⟨add_assoc A HV ss⟩
  haveI : Std.Commutative M.add := ⟨add_comm A HV ss⟩
  unfold rightAt leftAt last
  rw [suc_mul A HV ss k v,suc_mul A HV ss k y,mul_add A HV ss]
  ac_rfl

theorem context_left_copy_bit (m k u v x y z j r t:M.Num)(F W:M.Str)
    (h:Repeat M m k u v x y z F W)(hk:k=M.add (suc M j) r)(ht:strict M t v):
    M.bit (M.add (M.add u t) (M.mul j v)) W↔M.bit (M.add u t) F:=by
  rw [←copy_left_addr A HV ss]
  exact h.2.2.1 j (copy_indices A HV ss k j r hk).1 t ht

theorem context_right_copy_bit (m k u v x y z j r t:M.Num)(F W:M.Str)
    (h:Repeat M m k u v x y z F W)(hk:k=M.add (suc M j) r)(ht:strict M t y):
    M.bit (M.add (M.add (mid M u v x) t) (shiftRight M v y j r)) W↔
      M.bit (M.add (mid M u v x) t) F:=by
  rw [←copy_right_addr A HV ss u v x y k j r t hk]
  exact h.2.2.2.2.1 r (copy_indices A HV ss k j r hk).2 t ht

theorem context_inner_bit (m k u v x y z t:M.Num)(F W:M.Str)
    (h:Repeat M m k u v x y z F W)(ht:strict M t x):
    M.bit (M.add (leftAt M u v k) t) W↔M.bit (M.add (first M u v) t) F:=
  h.2.2.2.1 t ht

theorem context_outside_left_bit (m k u v x y z t:M.Num)(F W:M.Str)
    (h:Repeat M m k u v x y z F W)(ht:strict M t u):M.bit t W↔M.bit t F:=h.2.1 t ht

theorem context_outside_right_bit (m k u v x y z t:M.Num)(F W:M.Str)
    (h:Repeat M m k u v x y z F W)(ht:strict M t z):
    M.bit (M.add (rightAt M u v x y k k) t) W↔M.bit (M.add (last M u v x y) t) F:=
  h.2.2.2.2.2 t ht

#print axioms copy_indices
#print axioms copy_left_addr
#print axioms copy_right_addr
#print axioms copy_left_next
#print axioms copy_right_next
#print axioms copy_interval_span
#print axioms middle_addr_succ
#print axioms suffix_addr_succ
#print axioms context_left_copy_bit
#print axioms context_right_copy_bit
#print axioms context_inner_bit
#print axioms context_outside_left_bit
#print axioms context_outside_right_bit
end ATG.PaperIPumpingContextShift1075
