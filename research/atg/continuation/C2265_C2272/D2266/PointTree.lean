import Std
namespace D2266

-- For a fixed actual leaf, new comparison (R,E) gives exactly the old
-- comparison (R,B E) plus its chosen local E contribution; any retained
-- local boundary truth constraints remain identical.
theorem local_fiber_exact {W R E B : Type}
    (r : W→R) (e : W→E) (b : E→B)
    (cross : W→Prop) (u v : W) :
    ((r v,e v)=(r u,e u) ∧ cross v) ↔
      ((r v,b (e v))=(r u,b (e u)) ∧ e v=e u ∧ cross v) := by
  constructor
  · rintro ⟨h,hc⟩
    have hr := congrArg Prod.fst h
    have he := congrArg Prod.snd h
    exact ⟨Prod.ext hr (congrArg b he),he,hc⟩
  · rintro ⟨h,he,hc⟩
    exact ⟨Prod.ext (congrArg (fun x : R × B => x.1) h) he,hc⟩

theorem leaf_good_exact {W R E B : Type}
    (r : W→R) (e : W→E) (b : E→B)
    (cross localVal : W→Prop) (u v : W) :
    (((r v,e v)=(r u,e u) ∧ cross v) ∧ localVal v) ↔
      (((r v,b (e v))=(r u,b (e u)) ∧ e v=e u ∧ cross v) ∧ localVal v) := by
  exact and_congr (local_fiber_exact r e b cross u v) Iff.rfl

-- A nonempty equal-fiber catalogue contains one acceptance count at
-- least its mean. Local proof selects a possibly different slice per leaf.
theorem list_max_exists (xs : List Nat) (hn : xs ≠ []) :
    ∃ x∈xs, ∀ y∈xs, y≤x := by
  induction xs with
  | nil => exact False.elim (hn rfl)
  | cons a as ih =>
    by_cases ha : as=[]
    · subst as
      refine ⟨a,by simp,?_⟩
      intro y hy
      have e : y=a := by simpa using hy
      omega
    · obtain ⟨x,hx,hm⟩ := ih ha
      by_cases hax : a≤x
      · refine ⟨x,by simp [hx],?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with h|h
        · exact h ▸ hax
        · exact hm y h
      · refine ⟨a,by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with h|h
        · exact h ▸ Nat.le_refl a
        · exact Nat.le_trans (hm y h) (Nat.le_of_lt (Nat.lt_of_not_ge hax))

theorem sum_bound (xs : List Nat) (b : Nat)
    (h : ∀ x ∈ xs, x≤b) : xs.sum≤xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx:=h x (by simp)
    have ht:=ih (fun z hz=>h z (by simp [hz]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem local_slice_average (xs : List Nat) (hn : xs≠[]) :
    ∃ x∈xs, xs.sum≤xs.length*x := by
  obtain ⟨x,hx,hm⟩ := list_max_exists xs hn
  exact ⟨x,hx,sum_bound xs x hm⟩

-- Choose an actual accepted word in each locally dense slice, each
-- retaining the specified old boundary state. Exact D2258 merge of
-- those states realizes one compatible global public point.
theorem choose_local_merge {I W G E : Type}
    (State Dense : I→W→Prop) (merge : (I→W)→G)
    (proj : G→E) (Val : G→Prop) (InH : E→Prop)
    (hlocal : ∀ i,∃ w, State i w ∧ Dense i w)
    (assemble : ∀ w, (∀ i,State i (w i)) →
      Val (merge w) ∧ InH (proj (merge w))) :
    ∃ w : I→W, (∀ i,State i (w i) ∧ Dense i (w i)) ∧
      Val (merge w) ∧ InH (proj (merge w)) := by
  classical
  let w : I→W := fun i=>Classical.choose (hlocal i)
  have hs : ∀ i,State i (w i) ∧ Dense i (w i) :=
    fun i=>Classical.choose_spec (hlocal i)
  exact ⟨w,hs,assemble w (fun i=>(hs i).1)⟩

theorem tree_width_refine (p s r p' s' r' d k h : Nat)
    (hp:p'≤p+d) (hs:s'≤s+d) (hr:r'=r+d)
    (hRank:r≤p+s) (old:p+s-r+k≤h) :
    p'+s'-r'+k≤h+d := by omega

-- Scaled finite union bound budget for excluding cheap-probability
-- leaf states before selecting an actually successful old decoder path.
theorem low_event_budget (xs : List Nat) (n t a d : Nat)
    (hlen : xs.length≤n) (h : ∀ x∈xs,x≤t*a)
    (hd : 2*(n*(t*a))≤d) : 2*xs.sum≤d := by
  have hs := sum_bound xs (t*a) h
  have ht := Nat.mul_le_mul_right (t*a) hlen
  exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans hs ht)) hd

theorem successful_gap (s bad d : Nat)
    (hs : d≤s) (hb : 2*bad≤d) (hp : 0<d) : bad<s := by omega

#print axioms local_fiber_exact
#print axioms leaf_good_exact
#print axioms list_max_exists
#print axioms sum_bound
#print axioms local_slice_average
#print axioms choose_local_merge
#print axioms tree_width_refine
#print axioms low_event_budget
#print axioms successful_gap
end D2266
