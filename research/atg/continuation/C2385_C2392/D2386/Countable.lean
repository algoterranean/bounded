import Std
namespace D2386
noncomputable section

abbrev Bits := List Bool
inductive Datum where
  | num : Nat → Datum
  | str : Bits → Datum

def Selected (Y : Nat → Prop) (T v : Nat) : Prop :=
  (v=0 ∧ ¬Y 0) ∨ (v=T ∧ Y T) ∨
  ∃ u, u+1=v ∧ v≤T ∧ Y u ∧ ¬Y v

theorem boundary (Y : Nat → Prop) (T : Nat) :
    ∃ v, v≤T ∧ Selected Y T v := by
  classical
  by_cases h0 : Y 0
  · induction T with
    | zero => exact ⟨0,by omega,Or.inr (Or.inl ⟨rfl,h0⟩)⟩
    | succ T ih =>
      by_cases h : Y (T+1)
      · exact ⟨T+1,by omega,Or.inr (Or.inl ⟨rfl,h⟩)⟩
      · obtain ⟨v,hv,hs⟩ := ih
        rcases hs with hs|hs|hs
        · exact False.elim (hs.2 h0)
        · exact ⟨T+1,by omega,Or.inr (Or.inr ⟨T,rfl,by omega,hs.2,h⟩)⟩
        · obtain ⟨u,hu,hvt,hp,hn⟩ := hs
          exact ⟨v,by omega,Or.inr (Or.inr ⟨u,hu,by omega,hp,hn⟩)⟩
  · exact ⟨0,by omega,Or.inl ⟨rfl,h0⟩⟩

def slot (support : Nat → Nat) : Nat → Nat
  | 0 => support 0
  | j+1 => max (slot support j+1) (support (j+1))

theorem slot_support (support : Nat → Nat) (j : Nat) :
    support j ≤ slot support j := by
  cases j with
  | zero => simp [slot]
  | succ j => exact Nat.le_max_right _ _
theorem slot_step (support : Nat → Nat) (j : Nat) :
    slot support j < slot support (j+1) := by simp [slot]; omega
theorem slot_mono (support : Nat → Nat) {i j : Nat} (h:i<j) :
    slot support i < slot support j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hij : i=j
    · subst i
      exact slot_step support j
    · exact Nat.lt_trans (ih (by omega)) (slot_step support j)
theorem slot_inj (support : Nat → Nat) {i j : Nat}
    (h : slot support i=slot support j) : i=j := by
  by_cases h' : i<j
  · have := slot_mono support h'; omega
  · by_cases h'' : j<i
    · have := slot_mono support h''; omega
    · omega

def combine (metadata : List Nat) (a : List Nat) (j : Nat) : Nat :=
  if j<metadata.length then metadata.getD j 0 else a.getD (j-metadata.length) 0

theorem bounded_getD (a : List Nat) (T : Nat) (h : ∀ v∈a,v≤T) :
    ∀ j,a.getD j 0≤T := by
  intro j
  by_cases hj : j<a.length
  · apply h
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    simp
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : a.length≤j)]

theorem combine_bounded {metadata a : List Nat} {T : Nat}
    (hm : ∀ v∈metadata,v≤T) (ha : ∀ v∈a,v≤T) :
    ∀ j,combine metadata a j≤T := by
  intro j
  unfold combine
  split
  · exact bounded_getD metadata T hm _
  · exact bounded_getD a T ha _

theorem reserved_named (metadata a : List Nat) (j : Nat) :
    combine metadata a (metadata.length+j)=a.getD j 0 := by
  unfold combine
  rw [if_neg (by omega : ¬metadata.length+j<metadata.length)]
  simp

theorem combine_take {metadata a : List Nat} {s j : Nat} (hj : j<s) :
    combine metadata (a.take s) j = combine metadata a j := by
  unfold combine
  split
  · rfl
  · have hh : j-metadata.length<s := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hh]

-- A request has its actual presentation id, fixed arity tuple of evaluated
-- numeric/string terms, and finite term support. It reads only prior appointments.
def query {X : Type} (metadata : X → List Nat)
    (pres : Nat → Nat) (eval : Nat → X → (Nat → Nat) → List Datum)
    (Y : Nat → List Datum → X → Nat → Prop) (j : Nat) (x : X)
    (a : List Nat) (t : Nat) : Prop :=
  Y (pres j) (eval j x (combine (metadata x) a)) x t

def chosen {X : Type} (T : X → Nat) (metadata : X → List Nat)
    (support pres : Nat → Nat) (eval : Nat → X → (Nat → Nat) → List Datum)
    (Y : Nat → List Datum → X → Nat → Prop)
    (x : X) (a : List Nat) : Nat := by
  classical
  exact if h : ∃ j,slot support j=a.length then
    Classical.choose (boundary (query metadata pres eval Y (Classical.choose h) x a) (T x))
  else 0

theorem chosen_bound {X : Type} (T : X → Nat) (metadata : X → List Nat)
    (support pres : Nat → Nat) (eval : Nat → X → (Nat → Nat) → List Datum)
    (Y : Nat → List Datum → X → Nat → Prop) (x : X) (a : List Nat) :
    chosen T metadata support pres eval Y x a≤T x := by
  classical
  unfold chosen
  split
  · exact (Classical.choose_spec (boundary _ _)).1
  · omega

theorem chosen_selected {X : Type} (T : X → Nat) (metadata : X → List Nat)
    (support pres : Nat → Nat) (eval : Nat → X → (Nat → Nat) → List Datum)
    (Y : Nat → List Datum → X → Nat → Prop) (x : X) (a : List Nat) (j : Nat)
    (hslot : slot support j=a.length) :
    Selected (query metadata pres eval Y j x a) (T x)
      (chosen T metadata support pres eval Y x a) := by
  classical
  unfold chosen
  let h : ∃ j,slot support j=a.length := ⟨j,hslot⟩
  simp only [dif_pos h]
  have he : Classical.choose h=j := slot_inj support ((Classical.choose_spec h).trans hslot.symm)
  rw [← he]
  exact (Classical.choose_spec (boundary _ _)).2

def build {X : Type} (T : X → Nat) (metadata : X → List Nat)
    (support pres : Nat → Nat) (eval : Nat → X → (Nat → Nat) → List Datum)
    (Y : Nat → List Datum → X → Nat → Prop) (x : X) : Nat → List Nat
  | 0 => []
  | i+1 =>
    let a := build T metadata support pres eval Y x i
    a ++ [chosen T metadata support pres eval Y x a]

theorem build_length {X : Type} (T : X → Nat) (metadata : X → List Nat)
    (support pres : Nat → Nat) (eval : Nat → X → (Nat → Nat) → List Datum)
    (Y : Nat → List Datum → X → Nat → Prop) (x : X) (i : Nat) :
    (build T metadata support pres eval Y x i).length=i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [build,ih]

theorem build_bounded {X : Type} (T : X → Nat) (metadata : X → List Nat)
    (support pres : Nat → Nat) (eval : Nat → X → (Nat → Nat) → List Datum)
    (Y : Nat → List Datum → X → Nat → Prop) (x : X) (i : Nat) :
    ∀ v∈build T metadata support pres eval Y x i,v≤T x := by
  induction i with
  | zero => simp [build]
  | succ i ih =>
    intro v h
    simp only [build,List.mem_append,List.mem_singleton] at h
    rcases h with h|h
    · exact ih v h
    · subst v
      exact chosen_bound _ _ _ _ _ _ _ _

theorem build_prefix {X : Type} (T : X → Nat) (metadata : X → List Nat)
    (support pres : Nat → Nat) (eval : Nat → X → (Nat → Nat) → List Datum)
    (Y : Nat → List Datum → X → Nat → Prop) (x : X) {i k : Nat} (h:i≤k) :
    (build T metadata support pres eval Y x k).take i =
    build T metadata support pres eval Y x i := by
  induction k with
  | zero =>
    have : i=0 := by omega
    subst i
    rfl
  | succ k ih =>
    by_cases hik : i=k+1
    · subst i
      rw [List.take_of_length_le (by rw [build_length]; exact Nat.le_refl _)]
    · have hh:i≤k := by omega
      rw [build,List.take_append_of_le_length (by rw [build_length T metadata support pres eval Y x k]; exact hh)]
      exact ih hh

theorem stage_selected {X : Type} (T : X → Nat) (metadata : X → List Nat)
    (support pres : Nat → Nat) (eval : Nat → X → (Nat → Nat) → List Datum)
    (Y : Nat → List Datum → X → Nat → Prop)
    (hfinite : ∀ j x a b,(∀ k<support j,a k=b k)→eval j x a=eval j x b)
    (x : X) (j k : Nat) (hk : slot support j<k) :
    let a := build T metadata support pres eval Y x k
    Selected (query metadata pres eval Y j x a) (T x) (a.getD (slot support j) 0) := by
  let l:=slot support j
  let a:=build T metadata support pres eval Y x k
  let old:=build T metadata support pres eval Y x l
  have hlen : old.length=l := build_length _ _ _ _ _ _ _ _
  have hp : a.take l=old := build_prefix T metadata support pres eval Y x (i:=l) (k:=k) (by omega)
  have hp1 : a.take (l+1)=old++[chosen T metadata support pres eval Y x old] :=
    build_prefix T metadata support pres eval Y x (i:=l+1) (k:=k) (by omega)
  have hv : a.getD l 0=chosen T metadata support pres eval Y x old := by
    have hv' := congrArg (fun z:List Nat=>z.getD l 0) hp1
    simpa [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by omega : l<l+1),
      List.getElem?_append_right (by omega : old.length≤l),hlen] using hv'
  have he : eval j x (combine (metadata x) old)=eval j x (combine (metadata x) a) := by
    rw [← hp]
    apply hfinite
    intro z hz
    exact combine_take (by have h:=slot_support support j; omega)
  have hs:=chosen_selected T metadata support pres eval Y x old j hlen.symm
  unfold query at hs
  rw [he,← hv] at hs
  exact hs

def Eventually (p : Nat → Prop) : Prop := ∃ k,∀ i≥k,p i

/-- Countable coordinate model seed; same uniform finite avoidance as
    PaperIHardReservedAppointments, all numeric advice including metadata. -/
theorem countable_seed {X : Type} (budget T : X → Nat) (metadata : X → List Nat)
    (support pres : Nat → Nat) (eval : Nat → X → (Nat → Nat) → List Datum)
    (Y : Nat → List Datum → X → Nat → Prop) (Avoid : Nat → X → (Nat → Nat) → Prop)
    (hmeta : ∀ x v,v∈metadata x→v≤T x)
    (hfinite : ∀ j x a b,(∀ k<support j,a k=b k)→eval j x a=eval j x b)
    (hf : ∀ k,∃ x,k≤budget x ∧ ∀ a : Nat→Nat,(∀ j,a j≤T x)→∀ j<k,Avoid j x a) :
    ∃ x : Nat→X,∃ ts:Nat→List Nat,
      (∀ i,i≤budget (x i)) ∧ (∀ i,(ts i).length=i) ∧
      (∀ i j,combine (metadata (x i)) (ts i) j≤T (x i)) ∧
      (∀ j,Eventually (fun i=>Avoid j (x i) (combine (metadata (x i)) (ts i)))) ∧
      (∀ j,Eventually (fun i=>Selected (query metadata pres eval Y j (x i) (ts i))
         (T (x i)) ((ts i).getD (slot support j) 0))) := by
  let x i:=Classical.choose (hf i)
  let ts i:=build T metadata support pres eval Y (x i) i
  have hx i:=Classical.choose_spec (hf i)
  have hb i:=combine_bounded (hmeta (x i)) (build_bounded T metadata support pres eval Y (x i) i)
  refine ⟨x,ts,fun i=>(hx i).1,fun i=>build_length _ _ _ _ _ _ _ _,hb,?_,?_⟩
  · intro j
    exact ⟨j+1,fun i hi=>(hx i).2 _ (hb i) j (by omega)⟩
  · intro j
    exact ⟨slot support j+1,fun i hi=>stage_selected T metadata support pres eval Y hfinite (x i) j i (by omega)⟩

-- Minimal nonprincipal-ultrafilter laws used by the actual reserved
-- ambient pullback; an eventual fact is large, not necessarily converse.
structure Large where
  holds : (Nat → Prop) → Prop
  mono : ∀ {p q}, holds p → (∀ i,p i→q i) → holds q
  split : ∀ {p q}, holds (fun i=>p i∨q i) → holds p∨holds q
  notBoth : ∀ {p},holds (fun i=>¬p i)→¬holds p
  eventual : ∀ {p},Eventually p→holds p

def SelectedM {Num : Type} (zero top : Num) (le succ : Num→Num→Prop)
    (Y : Num→Prop) (t : Num) :=
  (t=zero ∧ ¬Y zero) ∨ (t=top ∧ Y top) ∨
  ∃ u,succ u t ∧ le t top ∧ Y u ∧ ¬Y t

/-- Generalized selected_los/reserved_hull_appointment pullback at the
    four named points. Coordinate Y need not be bounded or decidable. -/
theorem selected_pullback {Num : Type} (L : Large)
    (zero top t u : Num) (le succ : Num→Num→Prop) (Y : Num→Prop)
    (ys : Nat→Nat→Prop) (T v : Nat→Nat)
    (hsel : L.holds (fun i=>Selected (ys i) (T i) (v i)))
    (hzero : L.holds (fun i=>v i=0)→t=zero)
    (htop : L.holds (fun i=>v i=T i)→t=top)
    (hsucc : L.holds (fun i=>(v i-1)+1=v i)→succ u t)
    (hle : L.holds (fun i=>v i≤T i)→le t top)
    (hy0 : Y zero ↔ L.holds (fun i=>ys i 0))
    (hyT : Y top ↔ L.holds (fun i=>ys i (T i)))
    (hyu : Y u ↔ L.holds (fun i=>ys i (v i-1)))
    (hyt : Y t ↔ L.holds (fun i=>ys i (v i))) :
    SelectedM zero top le succ Y t := by
  have h := L.split hsel
  rcases h with h|h
  · exact Or.inl ⟨hzero (L.mono h (fun _ hi=>hi.1)),
      fun hh=>L.notBoth (L.mono h (fun _ hi=>hi.2)) (hy0.mp hh)⟩
  · rcases L.split h with h|h
    · exact Or.inr (Or.inl ⟨htop (L.mono h (fun _ hi=>hi.1)),hyT.mpr (L.mono h (fun _ hi=>hi.2))⟩)
    · have h' : L.holds (fun i=>(v i-1)+1=v i ∧ v i≤T i ∧ ys i (v i-1) ∧ ¬ys i (v i)) :=
        L.mono h (by
          intro i hi
          obtain ⟨w,hw,hl,hy,hn⟩:=hi
          have he:w=v i-1 := by omega
          subst w
          exact ⟨by omega,hl,hy,hn⟩)
      exact Or.inr (Or.inr ⟨u,hsucc (L.mono h' (fun _ hi=>hi.1)),
        hle (L.mono h' (fun _ hi=>hi.2.1)),
        hyu.mpr (L.mono h' (fun _ hi=>hi.2.2.1)),
        fun hh=>L.notBoth (L.mono h' (fun _ hi=>hi.2.2.2)) (hyt.mp hh)⟩)

/-- Actual shape of the solver-to-prefix bridge. Fixed arity can be
    encoded in Code; record type and instance type may depend on i.
    No ambient SAT reflection and no alternate-to-native record conversion. -/
theorem family_refute {Num Code Rec AR : Type}
    (zero top : Num) (le succ : Num→Num→Prop)
    (Prefix : Num→Prop)
    (init : Prefix zero) (missing : ¬Prefix top)
    (extend : ∀ u t,succ u t→le t top→Prefix u→Prefix t)
    (leZero : le zero top) (leTop : le top top)
    (lePred : ∀ u t,succ u t→le t top→le u top)
    (Legal : Nat→Code→Prop)
    (HullSat : Nat→Num→Prop)
    (Record : Nat→Code→Num→Rec→Bool→Prop)
    (Ambient : Nat→Code→Num→AR→Bool→Prop)
    (upward : ∀ i a v r b,Record i a v r b→∃ r',Ambient i a v r' b)
    (unique : ∀ i a v r s b c,Legal i a→le v top→Ambient i a v r b→Ambient i a v s c→b=c)
    (prefix_map : ∀ i v,le v top→(HullSat i v↔Prefix v))
    (appointments : ∀ i a,∃ t,SelectedM zero top le succ (fun v=>∃ r,Ambient i a v r true) t) :
    ∀ i,¬∃ a,Legal i a ∧ ∀ v,le v top→∃ r b,Record i a v r b ∧ (b=true↔HullSat i v) := by
  intro i h
  obtain ⟨a,ha,hD⟩:=h
  obtain ⟨t,ht⟩:=appointments i a
  have agree (v : Num) (hv : le v top) : (∃ r,Ambient i a v r true)↔Prefix v := by
    obtain ⟨r,b,hr,hb⟩:=hD v hv
    obtain ⟨r',hr'⟩:=upward i a v r b hr
    constructor
    · rintro ⟨s,hs⟩
      exact (prefix_map i v hv).mp (hb.mp (unique i a v r' s b true ha hv hr' hs))
    · intro hp
      have he:=hb.mpr ((prefix_map i v hv).mpr hp)
      subst b
      exact ⟨r',hr'⟩
  rcases ht with ht|ht|ht
  · exact ht.2 ((agree zero leZero).mpr init)
  · exact missing ((agree top leTop).mp ht.2)
  · obtain ⟨u,hu,hle,hy,hn⟩:=ht
    exact hn ((agree t hle).mpr (extend u t hu hle ((agree u (lePred u t hu hle)).mp hy)))

#print axioms boundary
#print axioms slot_inj
#print axioms combine_bounded
#print axioms reserved_named
#print axioms stage_selected
#print axioms countable_seed
#print axioms selected_pullback
#print axioms family_refute
end
end D2386
