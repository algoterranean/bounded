import Std
namespace ATG.AffineReads3154

inductive ReadTree (ι β : Type) where
  | leaf : β → ReadTree ι β
  | read : ι → ReadTree ι β → ReadTree ι β → ReadTree ι β

def run (x : ι→Bool) : ReadTree ι β→β
  | .leaf b => b
  | .read i l r => if x i then run x r else run x l

def consulted (x : ι→Bool) : ReadTree ι β→List ι
  | .leaf _ => []
  | .read i l r => i::(if x i then consulted x r else consulted x l)

-- Deterministic adaptive read index is supplied by previous observations.
-- It imposes no further constraints after those actual bit values agree.
theorem same_reads {ι β : Type} (x y : ι→Bool) (T : ReadTree ι β)
    (h : ∀ i∈consulted x T,x i=y i) :
    consulted x T=consulted y T ∧ run x T=run y T := by
  induction T with
  | leaf b => simp [consulted,run]
  | read i l r il ir =>
    have hi : x i=y i := h i (by simp [consulted])
    cases hx:x i
    · have hy:y i=false:=by rw [←hi,hx]
      have hr : ∀ j∈consulted x l,x j=y j := by
        intro j hj
        exact h j (by simp [consulted,hx,hj])
      obtain ⟨ha,hb⟩:=il hr
      simp [consulted,run,hx,hy,ha,hb]
    · have hy:y i=true:=by rw [←hi,hx]
      have hr : ∀ j∈consulted x r,x j=y j := by
        intro j hj
        exact h j (by simp [consulted,hx,hj])
      obtain ⟨ha,hb⟩:=ir hr
      simp [consulted,run,hx,hy,ha,hb]

def xorBits (a x : List Bool) : Bool :=
  (List.zipWith (fun i j=>i && j) a x).foldl Bool.xor false

-- Boolean affine observation offset cancels when equal to baseline.
theorem cancel_offset (c a b : Bool) :
    (Bool.xor c a=Bool.xor c b) ↔ a=b := by
  cases c <;> cases a <;> cases b <;> decide

-- Full literal-output injection implies an exact query transcript fiber
-- cannot contain two distinct codes.
theorem output_injective_fiber {X ι β : Type}
    (obs : X→ι→Bool) (T : ReadTree ι β) (f : X→β)
    (exact : ∀ x,run (obs x) T=f x) (inj : Function.Injective f)
    (x y : X) (h : ∀ i∈consulted (obs x) T,obs x i=obs y i) : x=y := by
  apply inj
  rw [←exact x,←exact y]
  exact (same_reads (obs x) (obs y) T h).2

-- Quantitative menu-cover counting step once exact affine fiber cardinality
-- and injective literal target bound are supplied.
theorem cover_rank_budget (h rank r size : Nat)
    (hf:size=2^(h-rank)) (hm:size≤r) :
    2^(h-rank)≤r := by omega

#print axioms same_reads
#print axioms cancel_offset
#print axioms output_injective_fiber
#print axioms cover_rank_budget
end ATG.AffineReads3154
