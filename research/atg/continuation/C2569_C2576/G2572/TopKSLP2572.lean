import Std
namespace ATG.PA2572
abbrev Word := List Bool

/-- Strict lexicographic order for equal-length words:
the first unequal bit is false versus true. -/
inductive Before : Word→Word→Prop where
  | lt (u v : Word) : Before (false::u) (true::v)
  | same (b : Bool) {u v : Word} : Before u v → Before (b::u) (b::v)

theorem before_append_right {u u' : Word} (h : Before u u') (v v' : Word) :
    Before (u++v) (u'++v') := by
  induction h with
  | lt u u' => exact Before.lt _ _
  | same b hh ih => exact Before.same b ih

theorem before_append_left (u : Word) {v v' : Word} (h : Before v v') :
    Before (u++v) (u++v') := by
  induction u with
  | nil => exact h
  | cons b u ih => exact Before.same b ih

theorem before_same_iff (b : Bool) (u v : Word) :
    Before (b::u) (b::v) ↔ Before u v := by
  constructor
  · intro h
    cases h with
    | same _ hh => exact hh
  · exact Before.same b

theorem before_append_iff {u u' : Word} (hlen : u.length=u'.length) (v v' : Word) :
    Before (u++v) (u'++v') ↔ Before u u' ∨ (u=u' ∧ Before v v') := by
  induction u generalizing u' with
  | nil =>
    have he : u'=[] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst u'
    constructor
    · intro h; exact Or.inr ⟨rfl,h⟩
    · rintro (h|h)
      · cases h
      · exact h.2
  | cons b u ih =>
    cases u' with
    | nil => simp at hlen
    | cons b' u' =>
      have hu : u.length=u'.length := by simp at hlen; exact hlen
      cases b <;> cases b'
      · simp only [List.cons_append,before_same_iff,List.cons.injEq,true_and]
        exact ih hu
      · constructor
        · intro _; exact Or.inl (Before.lt _ _)
        · intro _; exact Before.lt _ _
      · constructor
        · intro h; cases h
        · rintro (h|⟨h,_⟩)
          · cases h
          · cases h
      · simp only [List.cons_append,before_same_iff,List.cons.injEq,true_and]
        exact ih hu

theorem equal_append_pair {u u' v v' : Word}
    (hlen : u.length=u'.length) (h : u++v=u'++v') :
    u=u' ∧ v=v' := by
  have hu := congrArg (List.take u.length) h
  rw [List.take_left,hlen,List.take_left] at hu
  exact ⟨hu,List.append_cancel_left (hu ▸ h)⟩

/-- A top-K word has no injective family of K earlier distinct words. -/
def TopK (A : Word→Prop) (K : Nat) (w : Word) : Prop :=
  A w ∧ ¬∃ fb : Fin K→Word, Function.Injective fb ∧ ∀ i, A (fb i) ∧ Before (fb i) w

/-- No top-K concatenation needs a non-top-K component from its
chosen midpoint. Replacement words give K earlier DISTINCT outputs. -/
theorem top_components {A B U : Word→Prop} {K : Nat} {u v : Word}
    (hu : A u) (hv : B v)
    (closed : ∀ x y, A x→B y→U (x++y))
    (htop : TopK U K (u++v)) : TopK A K u ∧ TopK B K v := by
  constructor
  · refine ⟨hu,?_⟩
    rintro ⟨fb,hinj,hf⟩
    apply htop.2
    refine ⟨fun i => fb i ++ v,?_,?_⟩
    · intro i j hij
      exact hinj ((List.append_left_inj v).mp hij)
    · intro i
      exact ⟨closed _ _ (hf i).1 hv,before_append_right (hf i).2 _ _⟩
  · refine ⟨hv,?_⟩
    rintro ⟨fb,hinj,hf⟩
    apply htop.2
    refine ⟨fun i => u ++ fb i,?_,?_⟩
    · intro i j hij
      exact hinj (List.append_cancel_left hij)
    · intro i
      exact ⟨closed _ _ hu (hf i).1,before_append_left u (hf i).2⟩

/-- Exact nondeterministic labelled finite-state path semantics after
epsilon elimination, without path counting. -/
def Path {S : Type} (step : S→Bool→S→Prop) : S→S→Word→Prop
  | s,t,[] => s=t
  | s,t,b::w => ∃ r, step s b r ∧ Path step r t w

theorem path_append {S : Type} (step : S→Bool→S→Prop)
    (s t : S) (u v : Word) :
    Path step s t (u++v) ↔ ∃ r, Path step s r u ∧ Path step r t v := by
  induction u generalizing s with
  | nil =>
    constructor
    · intro h; exact ⟨s,rfl,h⟩
    · rintro ⟨r,hr,h⟩
      change s=r at hr
      subst r
      exact h
  | cons b u ih =>
    constructor
    · rintro ⟨r,hrs,hr⟩
      obtain ⟨mid,hm,hv⟩ := (ih r).mp hr
      exact ⟨mid,⟨r,hrs,hm⟩,hv⟩
    · rintro ⟨mid,⟨r,hrs,hr⟩,hv⟩
      exact ⟨r,hrs,(ih r).mpr ⟨mid,hr,hv⟩⟩

theorem top_path_parts {S : Type} (step : S→Bool→S→Prop)
    {s t : S} {u v : Word} {K : Nat}
    (h : TopK (Path step s t) K (u++v)) :
    ∃ r, TopK (Path step s r) K u ∧ TopK (Path step r t) K v := by
  obtain ⟨r,hu,hv⟩ := (path_append step s t u v).mp h.1
  refine ⟨r,top_components hu hv ?_ h⟩
  intro x y hx hy
  exact (path_append step s t x y).mpr ⟨r,hx,hy⟩

def Lang {S : Type} (step : S→Bool→S→Prop)
    (s t : S) (n : Nat) (w : Word) : Prop :=
  w.length=n ∧ Path step s t w

theorem top_fixed_parts {S : Type} (step : S→Bool→S→Prop)
    {s t : S} {w : Word} {L R K : Nat}
    (h : TopK (Lang step s t (L+R)) K w) :
    ∃ mid u v, w=u++v ∧
      TopK (Lang step s mid L) K u ∧
      TopK (Lang step mid t R) K v := by
  let u := w.take L
  let v := w.drop L
  have hlen := h.1.1
  have hu : u.length=L := by simp [u,List.length_take]; omega
  have hv : v.length=R := by simp [v,List.length_drop]; omega
  have he : w=u++v := (List.take_append_drop L w).symm
  have hp : Path step s t (u++v) := he ▸ h.1.2
  obtain ⟨mid,hl,hr⟩ := (path_append step s t u v).mp hp
  have ht : TopK (Lang step s t (L+R)) K (u++v) := he ▸ h
  refine ⟨mid,u,v,he,top_components ⟨hu,hl⟩ ⟨hv,hr⟩ ?_ ht⟩
  intro x y hx hy
  exact ⟨by rw [List.length_append,hx.1,hy.1],
    (path_append step s t x y).mpr ⟨mid,hx.2,hy.2⟩⟩

/-- Any top-K word in a union remains top-K in each member language
which contains it. Useful for final accepting-state union. -/
theorem top_restrict {A B : Word→Prop} {K : Nat} {w : Word}
    (sub : ∀ x,A x→B x) (hw : A w) (h : TopK B K w) : TopK A K w := by
  refine ⟨hw,?_⟩
  rintro ⟨f,hinj,hf⟩
  exact h.2 ⟨f,hinj,fun i => ⟨sub _ (hf i).1,(hf i).2⟩⟩

/-- Concatenation DAG node viewed extensionally as a tree. The indexed
reader uses the cached left length, never computes the expanded word. -/
inductive Piece where
  | empty
  | bit (b : Bool)
  | cat (cachedLeft : Nat) (l r : Piece)

def expand : Piece→Word
  | .empty => []
  | .bit b => [b]
  | .cat _ l r => expand l ++ expand r

def Good : Piece→Prop
  | .empty => True
  | .bit _ => True
  | .cat n l r => n=(expand l).length ∧ Good l ∧ Good r

def read : Piece→Nat→Option Bool
  | .empty,_ => none
  | .bit b,i => if i=0 then some b else none
  | .cat n l r,i => if i<n then read l i else read r (i-n)

theorem read_correct (p : Piece) (hg : Good p) (i : Nat) :
    read p i=(expand p)[i]? := by
  induction p generalizing i with
  | empty => simp [read,expand]
  | bit b =>
    cases i <;> simp [read,expand]
  | cat n l r ihl ihr =>
    obtain ⟨he,hl,hr⟩ := hg
    simp only [read,expand,List.getElem?_append]
    rw [he]
    split
    · exact ihl hl i
    · exact ihr hr _

#print axioms top_fixed_parts
#print axioms top_restrict
#print axioms before_append_iff
#print axioms equal_append_pair
#print axioms top_components
#print axioms path_append
#print axioms top_path_parts
#print axioms read_correct
end ATG.PA2572
