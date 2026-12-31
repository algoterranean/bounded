import NativeERSound2537
namespace A3270
open NativeERSound2537
def ml (s : Nat → Lit) (x : Lit) : Lit := if x.2 then s x.1 else flip (s x.1)
def mc (s : Nat → Lit) (c : Clause) : Clause := c.map (ml s)

theorem ml_flip (s : Nat → Lit) (p : Lit) :
    ml s (flip p)=flip (ml s p) := by
  rcases p with ⟨i,b⟩
  cases b <;> simp [ml,NativeERSound2537.flip]

theorem mc_subset (s : Nat → Lit) {a b : Clause} (h : subset a b=true) :
    subset (mc s a) (mc s b)=true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hx
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p,subset_mem h hp,rfl⟩)

theorem mc_taut (s : Nat → Lit) {a : Clause}
    (h : a.any (fun p => a.contains (flip p))=true) :
    (mc s a).any (fun p => (mc s a).contains (flip p))=true := by
  obtain ⟨p,hp,hf⟩:=List.any_eq_true.mp h
  apply List.any_eq_true.mpr
  refine ⟨ml s p,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  rw [←ml_flip]
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨flip p,List.contains_iff_mem.mp hf,rfl⟩)

/-- Alias collision can remove extra copies of the mapped pivot, but
never introduces a literal outside the mapped genuine resolvent. -/
theorem mapped_res_subset (s : Nat → Lit) (a b c : Clause) (p : Lit)
    (h : same (resolve a b p) c=true) :
    subset (resolve (mc s a) (mc s b) (ml s p)) (mc s c)=true := by
  have hs : subset (resolve a b p) c=true :=
    (show subset (resolve a b p) c=true ∧ subset c (resolve a b p)=true by simpa only [same,Bool.and_eq_true] using h).1
  apply List.all_eq_true.mpr
  intro x hx
  simp only [resolve,List.mem_append,List.mem_filter,bne_iff_ne] at hx
  rcases hx with hx|hx
  · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hx.1
    have hn : z≠p := fun he => hx.2 (congrArg (ml s) he)
    apply List.contains_iff_mem.mpr
    apply List.mem_map.mpr
    refine ⟨z,subset_mem hs (by simp [resolve,hz,hn]),rfl⟩
  · obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hx.1
    have hn : z≠flip p := by
      intro he
      apply hx.2
      rw [he,ml_flip]
    apply List.contains_iff_mem.mpr
    apply List.mem_map.mpr
    refine ⟨z,subset_mem hs (by simp [resolve,hz,hn]),rfl⟩

theorem mapped_res_two_steps (s : Nat → Lit) (a b c : Clause) (p : Lit)
    (n i j : Nat) (db : List Clause)
    (hi : db[i]?=some (mc s a)) (hj : db[j]?=some (mc s b))
    (ha : a.contains p=true) (hb : b.contains (flip p)=true)
    (h : same (resolve a b p) c=true)
    (bd : bounded n (mc s c)=true) :
    let V:=resolve (mc s a) (mc s b) (ml s p)
    step (n,db) (.resolution i j (ml s p) V)=some (n,db++[V]) ∧
    step (n,db++[V]) (.weakening db.length (mc s c))=some (n,db++[V]++[mc s c]) := by
  intro V
  have sub := mapped_res_subset s a b c p h
  have vb : bounded n V=true := by
    apply List.all_eq_true.mpr
    intro x hx
    exact List.all_eq_true.mp bd x (subset_mem sub hx)
  have ma : (mc s a).contains (ml s p)=true :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p,List.contains_iff_mem.mp ha,rfl⟩)
  have mb : (mc s b).contains (flip (ml s p))=true := by
    rw [←ml_flip]
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨flip p,List.contains_iff_mem.mp hb,rfl⟩)
  have sameV : same V V=true := by
    simp [same,subset,List.all_eq_true]
  have getV : (db++[V])[db.length]?=some V := by simp
  constructor
  · simp [step,hi,hj,List.contains_iff_mem.mp ma,List.contains_iff_mem.mp mb,←show V=resolve (mc s a) (mc s b) (ml s p) from rfl,sameV,vb]
  · have subV : subset V (mc s c)=true := sub
    simp [step,getV,subV,bd]

/-- Exact fresh extension definition under the updated signed map. -/
theorem mapped_extension_clauses (s : Nat → Lit) (z v : Nat) (a b : Lit)
    (hz : s z = (v,true)) :
    ([[ (z,false),a],[(z,false),b],[(z,true),NativeERSound2537.flip a,NativeERSound2537.flip b]] : List Clause).map (mc s) =
    [[(v,false),ml s a],[(v,false),ml s b],[(v,true),NativeERSound2537.flip (ml s a),NativeERSound2537.flip (ml s b)]] := by
  simp only [List.map_cons,List.map_nil,mc,ml_flip]
  simp [ml,NativeERSound2537.flip,hz]

theorem mapped_taut_step (s : Nat → Lit) (c : Clause) (n : Nat) (db : List Clause)
    (h : c.any (fun p => c.contains (NativeERSound2537.flip p))=true)
    (bd : bounded n (mc s c)=true) :
    step (n,db) (.tautology (mc s c))=some (n,db++[mc s c]) := by
  have hh := mc_taut s h
  unfold step
  simp only [bd,hh,Bool.and_self,if_true]

theorem mapped_weak_step (s : Nat → Lit) (a c : Clause) (n i : Nat) (db : List Clause)
    (hi : db[i]?=some (mc s a)) (h : subset a c=true)
    (bd : bounded n (mc s c)=true) :
    step (n,db) (.weakening i (mc s c))=some (n,db++[mc s c]) := by
  have hs := mc_subset s h
  simp [step,hi,hs,bd]

theorem map_empty (s : Nat → Lit) : mc s []=[] := rfl

#print axioms ml_flip
#print axioms mc_subset
#print axioms mc_taut
#print axioms mapped_res_subset
#print axioms mapped_res_two_steps
#print axioms mapped_extension_clauses
#print axioms mapped_taut_step
#print axioms mapped_weak_step
#print axioms map_empty
end A3270
