import Std
/-! Rebuilt finite diagonal-sector logic; no matrix library or native proof imports. -/
namespace RebuiltMixed2491

def mass {A : Type} (f : A→Bool) (xs : List A) : Nat := (xs.filter f).length

theorem mass_or_le {A : Type} (f g : A→Bool) (xs : List A) :
    mass (fun a=>f a || g a) xs ≤ mass f xs + mass g xs := by
  induction xs with
  | nil=>simp [mass]
  | cons a xs ih=>
    cases hf:f a <;> cases hg:g a <;> simp [mass,hf,hg] at ih ⊢ <;> omega

def unionPred {A : Type} (fs : List (A→Bool)) (a:A) : Bool := fs.any (fun f=>f a)

theorem mass_union_le {A : Type} (fs : List (A→Bool)) (xs : List A) :
    mass (unionPred fs) xs ≤ (fs.map (fun f=>mass f xs)).sum := by
  induction fs with
  | nil=>simp [unionPred,mass]
  | cons f fs ih=>
    change mass (fun a=>f a || unionPred fs a) xs ≤ _
    have h:=mass_or_le f (unionPred fs) xs
    simp only [List.map_cons,List.sum_cons]
    omega

theorem infeasible_sum_mass {A : Type} (fs : List (A→Bool)) (xs : List A)
    (hc:∀ a∈xs, unionPred fs a=true) :
    xs.length ≤ (fs.map (fun f=>mass f xs)).sum := by
  have he:mass (unionPred fs) xs=xs.length:=by
    unfold mass
    rw [List.filter_eq_self.mpr hc]
  rw [←he]
  exact mass_union_le fs xs

theorem joint_good_sector {A : Type} (fs : List (A→Bool)) (xs : List A)
    (h:(fs.map (fun f=>mass f xs)).sum<xs.length) :
    ∃ a∈xs,unionPred fs a=false := by
  classical
  apply Classical.byContradiction
  intro hn
  have hc:∀ a∈xs,unionPred fs a=true:=by
    intro a ha
    cases he:unionPred fs a
    · exact False.elim (hn ⟨a,ha,he⟩)
    · rfl
  exact Nat.not_lt_of_ge (infeasible_sum_mass fs xs hc) h

def status (i : Nat) (cuts : List Nat) : Prop := ∀ j∈cuts,i<j

def minCut (cap : Nat) : List Nat→Nat
  | []=>cap
  | j::js=>min j (minCut cap js)

theorem status_iff_min (cap i : Nat) (hi:i<cap) (cuts:List Nat) :
    status i cuts ↔ i<minCut cap cuts := by
  induction cuts with
  | nil=>simp [status,minCut,hi]
  | cons j js ih=>
    change (∀ k∈j::js,i<k) ↔ i<min j (minCut cap js)
    constructor
    · intro h
      have hj:=h j (by simp)
      have hjs:status i js:=fun k hk=>h k (List.mem_cons_of_mem _ hk)
      have ht:=ih.mp hjs
      omega
    · intro h k hk
      have hj:i<j:=by omega
      have hs:i<minCut cap js:=by omega
      rcases List.mem_cons.mp hk with rfl|hm
      · exact hj
      · exact (ih.mpr hs) k hm

def trueAdjacent (i:Nat) (cuts:List Nat) : Prop := status (i-1) cuts ∧ ¬ status i cuts

theorem trueAdjacent_iff_min (n i : Nat) (hi:1≤i) (hin:i≤n) (cuts:List Nat) :
    trueAdjacent i cuts ↔ minCut (n+1) cuts=i := by
  unfold trueAdjacent
  rw [status_iff_min (n+1) (i-1) (by omega),status_iff_min (n+1) i (by omega)]
  omega

def tuples (n : Nat) : Nat→List (List Nat)
  | 0=>[[]]
  | N+1=>(List.range n).flatMap (fun i=>(tuples n N).map (List.cons i))

theorem sum_const_map {A : Type} (l:List A) (x:Nat) :
    (l.map (fun _=>x)).sum=l.length*x := by
  induction l with
  | nil=>simp
  | cons a l ih=>simp [ih,Nat.succ_mul,Nat.add_comm]

theorem tuples_length (n N : Nat) : (tuples n N).length=n^N := by
  induction N with
  | zero=>simp [tuples]
  | succ N ih=>
    rw [tuples,List.length_flatMap]
    simp only [List.length_map,ih,sum_const_map,List.length_range,Nat.pow_succ,Nat.mul_comm]

def pureTuples (n N : Nat) : List (List Nat) := (List.range n).map (fun j=>List.replicate N j)

theorem pureTuples_length (n N : Nat) : (pureTuples n N).length=n := by simp [pureTuples]

def allEq (x : Nat) (l : List Nat) : Bool := l.all (fun y=> y==x)
def homogeneous (l : List Nat) : Bool := match l with
  | []=>true
  | x::xs=>allEq x xs

theorem flatMap_none (l : List Nat) (x : Nat) (v : List Nat)
    (h:x∉l) : l.flatMap (fun y=>if y=x then [v] else [])=[] := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    have ha:a≠x:=by intro h';subst a;exact h (by simp)
    have hl:x∉l:=fun hx=>h (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons,if_neg ha,ih hl]
    rfl

theorem flatMap_one (l : List Nat) (x : Nat) (v : List Nat)
    (hn:l.Nodup) (hx:x∈l) :
    l.flatMap (fun y=>if y=x then [v] else [])=[v] := by
  induction l with
  | nil=>simp at hx
  | cons a l ih=>
    obtain ⟨ha,hnd⟩:=List.nodup_cons.mp hn
    by_cases he:a=x
    · subst a
      have hnil:=flatMap_none l x v ha
      simp [List.flatMap_cons,hnil]
    · have hm:x∈l:=by rcases List.mem_cons.mp hx with h|h; exact False.elim (he h.symm); exact h
      simp [List.flatMap_cons,he,ih hnd hm]

theorem filter_allEq_tuples (n N x : Nat) (hx:x<n) :
    (tuples n N).filter (allEq x)=[List.replicate N x] := by
  induction N with
  | zero=>rfl
  | succ N ih=>
    rw [tuples,List.filter_flatMap]
    have he : (fun y=>(List.map (List.cons y) (tuples n N)).filter (allEq x))=
      (fun y=>if y=x then [List.replicate (N+1) x] else []) := by
      funext y
      rw [List.filter_map]
      by_cases hy:y=x
      · subst y
        have hp : (allEq x ∘ List.cons x)=allEq x := by funext l; simp [allEq]
        rw [hp,ih]
        simp [List.replicate_succ]
      · have hp : (allEq x ∘ List.cons y)=(fun _=>false) := by funext l; simp [allEq,hy]
        rw [hp]
        simp [hy]
    rw [he]
    exact flatMap_one _ x _ List.nodup_range (List.mem_range.mpr hx)

theorem flatMap_congr_mem {A B : Type} (l:List A) (f g:A→List B)
    (h:∀ x∈l,f x=g x) : l.flatMap f=l.flatMap g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [List.flatMap_cons,List.flatMap_cons,h a (by simp),ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))]

theorem filter_homogeneous_exact (n N : Nat) :
    (tuples n (N+1)).filter homogeneous=pureTuples n (N+1) := by
  rw [tuples,List.filter_flatMap]
  have he: (List.range n).flatMap (fun y=> (List.map (List.cons y) (tuples n N)).filter homogeneous)=
    (List.range n).flatMap (fun y=>[List.replicate (N+1) y]) := by
    apply flatMap_congr_mem
    intro y hy
    rw [List.filter_map]
    change List.map (List.cons y) ((tuples n N).filter (allEq y))=_
    rw [filter_allEq_tuples n N y (List.mem_range.mp hy)]
    rfl
  rw [he]
  unfold pureTuples
  induction (List.range n) with
  | nil=>rfl
  | cons a l ih=>simp [List.flatMap_cons,ih]

theorem complement_count {A : Type} (f:A→Bool) (l:List A) :
    (l.filter f).length + (l.filter (fun x=> !f x)).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases h:f a <;> simp [h] <;> omega

theorem mixed_count_exact (n N : Nat) :
    ((tuples n (N+1)).filter (fun l=> !homogeneous l)).length=n^(N+1)-n := by
  have h:=complement_count homogeneous (tuples n (N+1))
  rw [filter_homogeneous_exact,pureTuples_length,tuples_length] at h
  omega

#print axioms infeasible_sum_mass
#print axioms joint_good_sector
#print axioms trueAdjacent_iff_min
#print axioms tuples_length
#print axioms pureTuples_length
#print axioms mixed_count_exact
end RebuiltMixed2491
