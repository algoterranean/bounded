import GrammarClosedFail

/-! Actual complete CNF parse trees with exactly 2n−1 ordered nodes:
root and contiguous spans, child indices strictly later, unique parent
by a checked back-pointer and complete edge consistency. -/
namespace ATG.GrammarParseNodes
open ATG.GrammarRecords ATG.GrammarPumping ATG.GrammarCYK
open ATG.NonstandardStrings ATG.CanonicalStrings

structure Node where
  label : Nat
  lo : Nat
  hi : Nat
  parent : Nat
  left : Nat
  right : Nat
  branch : Bool
  deriving DecidableEq, Repr, Inhabited

def _root_.ATG.GrammarPumping.Tree.count {rs : List Rule} {a : Nat} : Tree rs a → Nat
  | .leaf _ => 1
  | .branch _ l r => 1+l.count+r.count

theorem _root_.ATG.GrammarPumping.Tree.count_pos {rs : List Rule} {a : Nat} (t : Tree rs a) : 0<t.count := by
  cases t <;> simp [Tree.count] <;> omega

theorem _root_.ATG.GrammarPumping.Tree.count_exact {rs : List Rule} {a : Nat} (t : Tree rs a) :
    t.count+1=2*t.size := by
  induction t <;> simp_all [Tree.count,Tree.size] <;> omega

def _root_.ATG.GrammarPumping.Tree.nodeAt {rs : List Rule} {a : Nat} (t : Tree rs a)
    (lo base par j : Nat) : Node :=
  match t with
  | .leaf _ => ⟨a,lo,lo+1,par,0,0,false⟩
  | .branch _ l r =>
    if j=base then ⟨a,lo,lo+l.size+r.size,par,base+1,base+1+l.count,true⟩
    else if j<base+1+l.count then l.nodeAt lo (base+1) base j
    else r.nodeAt (lo+l.size) (base+1+l.count) base j

theorem _root_.ATG.GrammarPumping.Tree.nodeAt_root {rs : List Rule} {a : Nat} (t : Tree rs a) (lo base par : Nat) :
    (t.nodeAt lo base par base).label=a ∧ (t.nodeAt lo base par base).lo=lo ∧
    (t.nodeAt lo base par base).hi=lo+t.size ∧ (t.nodeAt lo base par base).parent=par := by
  cases t <;> simp [Tree.nodeAt,Tree.size,Nat.add_assoc]

def RowOK (q n N : Nat) (rs : List Rule) (F : List Bool) (f : Nat→Node) (j : Nat) : Prop :=
  let v := f j
  v.label<q ∧ v.lo<v.hi ∧ v.hi≤n ∧
    if v.branch then
      j<v.left ∧ v.left<N ∧ j<v.right ∧ v.right<N ∧ v.left≠v.right ∧
      (f v.left).parent=j ∧ (f v.right).parent=j ∧
      (f v.left).lo=v.lo ∧ (f v.left).hi=(f v.right).lo ∧ (f v.right).hi=v.hi ∧
      Rule.binary v.label (f v.left).label (f v.right).label∈rs
    else
      v.hi=v.lo+1 ∧ Rule.terminal v.label (F[v.lo]?.getD false)∈rs

def ParentOK (base : Nat) (f : Nat→Node) (j : Nat) : Prop :=
  base≤(f j).parent ∧ (f j).parent<j ∧ (f (f j).parent).branch=true ∧
    ((f (f j).parent).left=j ∨ (f (f j).parent).right=j)

theorem row_lift {q n N N' b j : Nat} {rs : List Rule} {F : List Bool} {f g : Nat→Node}
    (hN : N≤N') (hj : b≤j) (hj' : j<N)
    (he : ∀ k,b≤k → k<N → f k=g k) (h : RowOK q n N rs F f j) :
    RowOK q n N' rs F g j := by
  unfold RowOK at h ⊢
  rw [← he j hj hj']
  obtain ⟨h1,h2,h3,h⟩ := h
  refine ⟨h1,h2,h3,?_⟩
  by_cases ht : (f j).branch=true
  · simp only [if_pos ht] at h ⊢
    obtain ⟨hl,hl',hr,hr',hne,hp,hp',hlo,hm,hhi,hRule⟩ := h
    rw [← he _ (by omega) hl',← he _ (by omega) hr']
    exact ⟨hl,hl'.trans_le hN,hr,hr'.trans_le hN,hne,hp,hp',hlo,hm,hhi,hRule⟩
  · simpa only [if_neg ht] using h

theorem parent_lift {b b' j N : Nat} {f g : Nat→Node}
    (hb : b≤b') (hj : b'≤j) (hj' : j<N)
    (he : ∀ k,b'≤k → k<N → f k=g k) (h : ParentOK b' f j) : ParentOK b g j := by
  unfold ParentOK at h ⊢
  obtain ⟨h1,h2,h3,h4⟩ := h
  rw [← he j hj hj',← he _ h1 (by omega)]
  exact ⟨hb.trans h1,h2,h3,h4⟩

theorem leaf_slice (F : List Bool) (i : Nat) (h : i<F.length) :
    slice F i (i+1)=[F[i]?.getD false] := by
  have hl : (slice F i (i+1)).length=1 := by rw [slice_length _ _ _ (by omega)]; omega
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hl
  have hh := congrArg (fun l : List Bool => l[0]?) hx
  simp [slice,h] at hh
  rw [hx,List.getElem?_eq_getElem h]
  simp_all

theorem _root_.ATG.GrammarPumping.Tree.block {rs : List Rule} {a : Nat} (t : Tree rs a)
    (q n lo base par : Nat) (F : List Bool) (hv : ∀ r∈rs,ValidRule q r)
    (hn : n≤F.length) (hspan : lo+t.size≤n)
    (hword : slice F lo (lo+t.size)=t.word) :
    (∀ j,base≤j → j<base+t.count →
      RowOK q n (base+t.count) rs F (t.nodeAt lo base par) j) ∧
    (∀ j,base<j → j<base+t.count →
      ParentOK base (t.nodeAt lo base par) j) := by
  induction t generalizing lo base par with
  | @leaf a b hR =>
    have ha := hv _ hR
    change a<q at ha
    refine ⟨?_,?_⟩
    · intro j hj hj'
      have he : j=base := by simp [Tree.count] at hj'; omega
      subst j
      have hlen : lo<F.length := by simp [Tree.size] at hspan; omega
      have hbit : F[lo]?.getD false=b := by
        rw [Tree.size,Tree.word,leaf_slice _ _ hlen] at hword
        simpa using hword
      simp [RowOK,Tree.nodeAt,Tree.size,ha,hbit,hR]
      simp [Tree.size] at hspan
      omega
    · intro j hj hj'; simp [Tree.count] at hj'; omega
  | @branch a b c hR l r ihl ihr =>
    have ha := hv _ hR
    change a<q ∧ b<q ∧ c<q at ha
    let mid := base+1+l.count
    let split := lo+l.size
    let nend := lo+l.size+r.size
    let last := base+1+l.count+r.count
    let f := (Tree.branch hR l r).nodeAt lo base par
    have hlp := l.size_pos
    have hrp := r.size_pos
    have hlc := l.count_pos
    have hrc := r.count_pos
    have hspan' : nend≤n := by dsimp [nend]; simp [Tree.size,Nat.add_assoc] at hspan; omega
    have hword' : slice F lo nend=l.word++r.word := by
      simpa [nend,Tree.size,Tree.word,Nat.add_assoc] using hword
    have happ := slice_split F lo split nend (by dsimp [split]; omega) (by dsimp [split,nend]; omega)
    have hlen1 : (slice F lo split).length=l.word.length := by
      rw [slice_length _ _ _ (by dsimp [split,nend] at *; omega),l.word_length]
      dsimp [split]
      omega
    have he : slice F lo split++slice F split nend=l.word++r.word := happ.symm.trans hword'
    have he1 : slice F lo split=l.word := by
      have hh := congrArg (List.take l.word.length) he
      rw [List.take_append_of_le_length (by omega : l.word.length≤(slice F lo split).length),
          List.take_append_of_le_length (Nat.le_refl _),List.take_length] at hh
      rwa [List.take_of_length_le (by omega : (slice F lo split).length≤l.word.length)] at hh
    have he2 : slice F split nend=r.word := by
      rw [he1] at he
      exact List.append_cancel_left he
    have hL := ihl lo (base+1) base (by dsimp [nend] at hspan'; omega) he1
    have hR' := ihr split mid base (by dsimp [split,nend] at *; omega) (by simpa [split,nend] using he2)
    have hL_eq (j : Nat) (hj : base+1≤j) (hj' : j<mid) :
        l.nodeAt lo (base+1) base j=f j := by
      have he : j≠base := by omega
      simp [f,Tree.nodeAt,he,show j<base+1+l.count from hj']
    have hR_eq (j : Nat) (hj : mid≤j) :
        r.nodeAt split mid base j=f j := by
      have he : j≠base := by dsimp [mid] at hj; omega
      have hn' : ¬j<base+1+l.count := by exact Nat.not_lt_of_ge hj
      simp [f,Tree.nodeAt,he,hn',split,mid]
    have hroot : f base=⟨a,lo,nend,par,base+1,mid,true⟩ := by
      simp [f,Tree.nodeAt,nend,mid]
    have hlroot := l.nodeAt_root lo (base+1) base
    have hrroot := r.nodeAt_root split mid base
    have hll := hL_eq (base+1) (Nat.le_refl _) (by dsimp [mid]; omega)
    have hrr := hR_eq mid (Nat.le_refl _)
    rw [hll] at hlroot
    rw [hrr] at hrroot
    have hcount : base+(Tree.branch hR l r).count=last := by
      simp [Tree.count,last,Nat.add_assoc]
    change (∀ j,base≤j → j<base+(Tree.branch hR l r).count →
      RowOK q n (base+(Tree.branch hR l r).count) rs F f j) ∧
      (∀ j,base<j → j<base+(Tree.branch hR l r).count → ParentOK base f j)
    rw [hcount]
    refine ⟨?_,?_⟩
    · intro j hj hj'
      by_cases he : j=base
      · subst j
        unfold RowOK
        rw [hroot]
        simp only [if_true]
        exact ⟨ha.1,by dsimp [nend]; omega,hspan',by omega,by dsimp [last]; omega,
          by dsimp [mid]; omega,by dsimp [mid,last]; omega,by dsimp [mid]; omega,
          hlroot.2.2.2,hrroot.2.2.2,hlroot.2.1,
          hlroot.2.2.1.trans hrroot.2.1.symm,
          hrroot.2.2.1,by rw [hlroot.1,hrroot.1]; exact hR⟩
      · by_cases hmid : j<mid
        · exact row_lift (show mid≤last by dsimp [mid,last]; omega) (by omega) hmid hL_eq
            (hL.1 j (by omega) hmid)
        · have hge : mid≤j := by omega
          exact row_lift (show mid+r.count≤last by dsimp [mid,last]; omega)
            hge (by dsimp [mid,last] at *; omega) (fun k hk _=>hR_eq k hk)
            (hR'.1 j hge (by dsimp [mid,last] at *; omega))
    · intro j hj hj'
      by_cases h1 : j=base+1
      · subst j
        unfold ParentOK
        rw [hlroot.2.2.2,hroot]
        exact ⟨by omega,by omega,rfl,Or.inl rfl⟩
      · by_cases hmid : j=mid
        · subst j
          unfold ParentOK
          rw [hrroot.2.2.2,hroot]
          exact ⟨by omega,by dsimp [mid]; omega,rfl,Or.inr rfl⟩
        · by_cases hL' : j<mid
          · exact parent_lift (show base≤base+1 by omega) (by omega) hL' hL_eq
              (hL.2 j (by omega) hL')
          · have hge : mid<j := by omega
            exact parent_lift (show base≤mid by dsimp [mid]; omega) (by omega)
              (show j<mid+r.count by dsimp [mid,last] at *; omega)
              (fun k hk _=>hR_eq k hk)
              (hR'.2 j hge (by dsimp [mid,last] at *; omega))

def TreeLocal (q n N : Nat) (rs : List Rule) (F : List Bool) (f : Nat→Node) : Prop :=
  0<n ∧ N+1=2*n ∧ (f 0).label=0 ∧ (f 0).lo=0 ∧ (f 0).hi=n ∧ (f 0).parent=0 ∧
    (∀ j<N, RowOK q n N rs F f j) ∧ (∀ j<N,0<j → ParentOK 0 f j)

theorem treeLocal_derives {q n N : Nat} {rs : List Rule} {F : List Bool} {f : Nat→Node}
    (h : TreeLocal q n N rs F f) (hn : n≤F.length) :
    Derive rs 0 (F.take n) := by
  obtain ⟨hn',hN,hlabel,hlo,hhi,hp,hrows,hparents⟩ := h
  have hP (d : Nat) : ∀ j<N,N-j=d → Derive rs (f j).label (slice F (f j).lo (f j).hi) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j hj hd
      have hr := hrows j hj
      unfold RowOK at hr
      obtain ⟨ha,hlo',hhi',hr⟩ := hr
      split at hr
      · obtain ⟨hl,hl',hr,hr',hne,hp,hp',hlo,hm,hhi,hR⟩ := hr
        have hleft := ih (N-(f j).left) (by omega) _ hl' rfl
        have hright := ih (N-(f j).right) (by omega) _ hr' rfl
        have hlrow := hrows _ hl'
        have hrrow := hrows _ hr'
        unfold RowOK at hlrow hrrow
        have hproper1 := hlrow.2.1
        have hproper2 := hrrow.2.1
        rw [hlo,hm] at hleft
        rw [hhi] at hright
        rw [slice_split _ _ ((f (f j).right).lo) _ (by omega) (by omega)]
        exact Derive.branch hR hleft hright
      · obtain ⟨he,hr⟩ := hr
        rw [he,leaf_slice _ _ (by omega)]
        exact Derive.leaf hr
  have hroot := hP N 0 (by omega) (by omega)
  simpa [hlabel,hlo,hhi,slice] using hroot

theorem derives_treeLocal {q n : Nat} {rs : List Rule} {F : List Bool}
    (hv : ∀ r∈rs,ValidRule q r) (hn : n≤F.length)
    (hd : Derive rs 0 (F.take n)) :
    ∃ N : Nat, ∃ f : Nat→Node, TreeLocal q n N rs F f := by
  obtain ⟨t,ht⟩ := fromDerive hd
  have hsize : t.size=n := by
    rw [← t.word_length,ht,List.length_take,Nat.min_eq_left hn]
  let f := t.nodeAt 0 0 0
  have hroot := t.nodeAt_root 0 0 0
  have hblock := t.block q n 0 0 0 F hv hn (by omega) (by simpa [hsize,slice] using ht.symm)
  refine ⟨t.count,f,by rw [← hsize]; exact t.size_pos,by rw [← hsize]; exact t.count_exact,
    hroot.1,hroot.2.1,by rw [← hsize]; simpa [f] using hroot.2.2.1,hroot.2.2.2,?_ ,?_⟩
  · intro j hj
    simpa [f] using hblock.1 j (by omega) (by omega)
  · intro j hj hpos
    exact hblock.2 j hpos (by omega)

/-- Every nonroot index has precisely one actual parent: both forward
edges must point back to the stored parent. -/
theorem parent_unique {q n N : Nat} {rs : List Rule} {F : List Bool} {f : Nat→Node}
    (h : TreeLocal q n N rs F f) (j : Nat) (hj : j<N) (hj' : 0<j) :
    ∃! p : Nat, p<N ∧ (f p).branch=true ∧ ((f p).left=j ∨ (f p).right=j) := by
  have hpar := h.2.2.2.2.2.2.2 j hj hj'
  have hrows := h.2.2.2.2.2.2.1
  refine ⟨(f j).parent,⟨hpar.2.1.trans hj,hpar.2.2.1,hpar.2.2.2⟩,?_⟩
  rintro p ⟨hp,hbranch,hchild⟩
  have hrow := hrows p hp
  unfold RowOK at hrow
  dsimp only at hrow
  rw [if_pos hbranch] at hrow
  obtain ⟨_,_,_,_,_,_,_,_,hl,hr,_,_,_,_⟩ := hrow
  rcases hchild with he|he
  · exact (he ▸ hl).symm
  · exact (he ▸ hr).symm

#print axioms Tree.count_pos
#print axioms Tree.count_exact
#print axioms Tree.nodeAt_root
#print axioms row_lift
#print axioms parent_lift
#print axioms leaf_slice
#print axioms Tree.block
#print axioms treeLocal_derives
#print axioms derives_treeLocal
#print axioms parent_unique
end ATG.GrammarParseNodes
