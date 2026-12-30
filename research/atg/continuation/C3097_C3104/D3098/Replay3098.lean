import Std
namespace ATG.Replay3098

-- Totalized physical candidate producer, composed with KPT terms.
-- The record can vary with the raw alias even for the same canonical key.
def replay {E F W Z K : Type}
    (R : E → F → Z) (key : F → K) (e : E) :
    List (E → List Z → F × W) → List Z → List (K × Z)
  | [], _ => []
  | t::ts, past =>
    let raw := (t e past).1
    let result := R e raw
    (key raw, result) :: replay R key e ts (past ++ [result])

theorem composed_signs {E F W Z K : Type}
    (R : E → F → Z) (key : F → K) (sign : Z → Bool)
    (sg : E → K → Bool) (e : E)
    (h : ∀ f, sign (R e f) = sg e (key f))
    (ts : List (E → List Z → F × W)) (past : List Z) :
    (replay R key e ts past).map (fun p => sign p.2) =
    ((replay R key e ts past).map Prod.fst).map (sg e) := by
  induction ts generalizing past with
  | nil => rfl
  | cons t ts ih =>
    simp only [replay,List.map_cons]
    rw [h, ih]

theorem composed_key_prefix_signs {K : Type}
    (old new : K → Bool) (pre : List K)
    (h : ∀ k ∈ pre, old k = new k) :
    pre.map old = pre.map new := by
  induction pre with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons]
    rw [h k (by simp),ih (fun k' hk' => h k' (by simp [hk']))]

def FirstIncrease (a b : List Bool) : Prop :=
  ∃ pre xs ys : List Bool, a=pre ++ false::xs ∧ b=pre ++ true::ys

-- Same canonical key prefix, even when every raw alias and its actual
-- physical candidate record independently changes.
theorem patch_first_key {K : Type} (old new : K → Bool)
    (pre a b : List K) (k : K)
    (hpre : ∀ j ∈ pre, old j = new j)
    (h0 : old k=false) (h1 : new k=true) :
    FirstIncrease ((pre ++ k::a).map old) ((pre ++ k::b).map new) := by
  refine ⟨pre.map old, a.map old,b.map new,?_,?_⟩
  · simp [h0]
  · rw [List.map_append,List.map_cons,h1,← composed_key_prefix_signs old new pre hpre]

def value : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 2^bs.length else 0) + value bs

theorem value_bound (xs : List Bool) : value xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    rw [value,List.length_cons,Nat.pow_succ]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem value_prefix_lt (pre xs ys : List Bool)
    (h : xs.length=ys.length) (lt : value xs < value ys) :
    value (pre++xs) < value (pre++ys) := by
  induction pre with
  | nil => simpa using lt
  | cons b bs ih =>
    simp only [List.cons_append,value,List.length_append,h]
    omega

theorem first_increase_rank {a b : List Bool}
    (hlen : a.length=b.length) (hi : FirstIncrease a b) :
    value a < value b := by
  obtain ⟨pre,xs,ys,ha,hb⟩ := hi
  subst a
  subst b
  have hs : xs.length=ys.length := by simp only [List.length_append,List.length_cons] at hlen; omega
  apply value_prefix_lt
  · simp [hs]
  · simp only [value,Bool.false_eq_true,if_false,if_true,Nat.zero_add]
    have hbnd := value_bound xs
    rw [hs] at hbnd
    omega

-- A retained canonical witness lifts to every actual raw alias.
theorem witness_lift {F K V W : Type}
    (key : F→K) (cv : K→V→Prop) (val : F→W→Prop)
    (project : F→W→V) (lift : F→V→W)
    (hp : ∀ f w, val f w → cv (key f) (project f w))
    (hl : ∀ f v, cv (key f) v → val f (lift f v))
    (old new : F) (w : W) (hw : val old w) (hkey : key old=key new) :
    val new (lift new (project old w)) := by
  apply hl
  rw [←hkey]
  exact hp old w hw

#print axioms composed_signs
#print axioms composed_key_prefix_signs
#print axioms patch_first_key
#print axioms value_bound
#print axioms value_prefix_lt
#print axioms first_increase_rank
#print axioms witness_lift
end ATG.Replay3098
