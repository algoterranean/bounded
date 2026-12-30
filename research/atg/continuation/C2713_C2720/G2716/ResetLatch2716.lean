import Std
namespace ATG.G2716
structure Q where
  seen : Bool
  pending : Bool
  deriving DecidableEq, Repr

def zero : Q := ⟨false,false⟩
def step (q:Q) (b:Bool) : Q :=
  if b then if q.pending then zero else ⟨q.seen,true⟩
  else ⟨q.seen || q.pending,false⟩

def run (q:Q) : List Bool → Q
  | [] => q
  | b::bs => run (step q b) bs

theorem run_append (q:Q) (a b:List Bool) : run q (a++b)=run (run q a) b := by
  induction a generalizing q with
  | nil=>rfl
  | cons x xs ih=>exact ih (step q x)

theorem zeros (q:Bool) (k:Nat) : run ⟨q,false⟩ (List.replicate k false)=⟨q,false⟩ := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [List.replicate_succ,run,step,ih]

-- Actual row = high field 0...0, optionally value 1, then low field all zero.
def dataRow (k:Nat) (h:Bool):List Bool := List.replicate (k+1) false ++ [h] ++ List.replicate (k+2) false
-- Actual marker row = high field 0...011, then low field all zero.
def marker (k:Nat) :List Bool := List.replicate k false ++ [false,true,true] ++ List.replicate (k+3) false
-- Use equal width k+3 (dataRow at k+1).
theorem data_exact (q:Bool) (k:Nat) (h:Bool) : run ⟨q,false⟩ (dataRow k h)=⟨q||h,false⟩ := by
  rw [dataRow,run_append,run_append,zeros]
  simp only [run,step]
  cases h <;> cases q <;> simp [run,step,zeros,List.replicate_succ]

theorem marker_reset (q:Q) (k:Nat) : run q (marker k)=zero := by
  unfold marker
  rw [run_append,run_append]
  -- First explicit zero flushes pending and two ones reset.
  simp only [run,step]
  cases hq:run q (List.replicate k false) with
  | mk a b => cases a <;> cases b <;> simp [zero,step,run,zeros,List.replicate_succ]

def rows (k:Nat) (hs:List Bool) : List Bool := hs.flatMap (dataRow (k+1))

theorem rows_exact (q:Bool) (k:Nat) (hs:List Bool) : run ⟨q,false⟩ (rows k hs)=⟨q||hs.any id,false⟩ := by
  induction hs generalizing q with
  | nil=>simp [rows,run]
  | cons h hs ih=>
    simp only [rows,List.flatMap_cons,run_append,data_exact]
    change run ⟨q||h,false⟩ (rows k hs)=_
    rw [ih]
    cases q <;> cases h <;> simp

theorem block_exact (q:Q) (k:Nat) (hs:List Bool) :
    run q (marker k ++ rows k hs)=⟨hs.any id,false⟩ := by
  rw [run_append,marker_reset]
  exact rows_exact false k hs

def enc (q:Q):Nat := q.seen.toNat+2*q.pending.toNat

def update (z:Nat) (b:Bool):Nat :=
  if b then if z/2%2=1 then 0 else 2+z%2
  else if z/2%2=1 then 1 else z%2

theorem enc_step (q:Q) (b:Bool) : update (enc q) b=enc (step q b) := by
  cases q with | mk a p=>cases a <;> cases p <;> cases b <;> decide

theorem update_mod (z:Nat) (b:Bool) (q:Q) (h:z%4=enc q) : update z b=enc (step q b) := by
  have h1:z%2=enc q%2:=by omega
  have h2:z/2%2=enc q/2%2:=by omega
  rw [update,h1,h2]
  exact enc_step q b

def scan (z:Nat) : List Bool→Nat
  | []=>z
  | b::bs=>scan (4*z+update z b) bs

theorem enc_bound (q:Q):enc q<4 := by cases q with | mk a b =>cases a <;> cases b <;> decide

theorem scan_state (q:Q) (z:Nat) (bs:List Bool) (h:z%4=enc q): scan z bs%4=enc (run q bs) := by
  induction bs generalizing q z with
  | nil=>exact h
  | cons b bs ih=>
    simp only [scan,run]
    apply ih
    rw [Nat.mul_add_mod_self_left]
    rw [update_mod z b q h,Nat.mod_eq_of_lt (enc_bound _)]

#print axioms run_append
#print axioms zeros
#print axioms data_exact
#print axioms marker_reset
#print axioms rows_exact
#print axioms block_exact
#print axioms enc_step
#print axioms update_mod
#print axioms scan_state
end ATG.G2716
