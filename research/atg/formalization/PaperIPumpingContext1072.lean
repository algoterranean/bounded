import GrammarPumping

/-! Genuine complete ordinary CNF pumping with actual context repetition;
this supplies a standard combinatorial lemma, not an internal V0 table
constructor. -/
namespace ATG.PaperIPumpingContext1072
open ATG.GrammarRecords ATG.GrammarPumping

structure Context {rules : List Rule} (a b : Nat) where
  pre : List Bool
  post : List Bool
  fill : Tree rules b → Tree rules a
  exactWord : ∀ t, (fill t).word=pre++t.word++post

def Context.id {rules : List Rule} (a : Nat) : Context (rules:=rules) a a :=
  ⟨[],[],fun t=>t,by simp⟩

def Context.comp {rules : List Rule} {a b c : Nat}
    (A : Context (rules:=rules) a b) (B : Context (rules:=rules) b c) : Context (rules:=rules) a c :=
  ⟨A.pre++B.pre,B.post++A.post,A.fill ∘ B.fill,by intro t; simp [Function.comp_def,A.exactWord,B.exactWord,List.append_assoc]⟩

def Context.left {rules : List Rule} {a b c : Nat}
    (hr : Rule.binary a b c ∈ rules) (r : Tree rules c) : Context (rules:=rules) a b :=
  ⟨[],r.word,fun t=>.branch hr t r,by intro t; simp [Tree.word]⟩

def Context.right {rules : List Rule} {a b c : Nat}
    (hr : Rule.binary a b c ∈ rules) (l : Tree rules b) : Context (rules:=rules) a c :=
  ⟨l.word,[],fun t=>.branch hr l t,by intro t; simp [Tree.word]⟩

theorem path_context {rules : List Rule} {a : Nat} (t : Tree rules a) :
    ∀ b∈t.path,∃ (C : Context (rules:=rules) a b) (v : Tree rules b), C.fill v=t := by
  induction t with
  | @leaf a c hr =>
    intro b hb
    simp [Tree.path] at hb
    subst b
    exact ⟨Context.id a,Tree.leaf hr,rfl⟩
  | @branch a b c hr l r ihl ihr =>
    intro d hd
    simp only [Tree.path,List.mem_cons] at hd
    rcases hd with he|hd
    · subst d
      exact ⟨Context.id a,.branch hr l r,rfl⟩
    · split at hd
      · obtain ⟨C,v,h⟩ := ihl d hd
        exact ⟨(Context.left hr r).comp C,v,by simp [Context.comp,Context.left,h]⟩
      · obtain ⟨C,v,h⟩ := ihr d hd
        exact ⟨(Context.right hr l).comp C,v,by simp [Context.comp,Context.right,h]⟩

theorem repeated_context {rules : List Rule} {a : Nat} (t : Tree rules a)
    (h : ¬t.path.Nodup) :
    ∃ b,∃ (O : Context (rules:=rules) a b) (C : Context (rules:=rules) b b) (v : Tree rules b),
      O.fill (C.fill v)=t ∧ 0<C.pre.length+C.post.length ∧ (C.fill v).size≤t.size := by
  induction t with
  | leaf => simp [Tree.path] at h
  | @branch a b c hr l r ihl ihr =>
    simp only [Tree.path,List.nodup_cons,not_and_or,not_not] at h
    split at h
    · rcases h with ha|hn
      · obtain ⟨C,v,h⟩ := path_context l a ha
        refine ⟨a,Context.id a,(Context.left hr r).comp C,v,?_,?_,?_⟩
        · simp [Context.id,Context.comp,Context.left,h]
        · simp [Context.comp,Context.left,r.word_length]; have hh := r.size_pos; omega
        · simp [Context.comp,Context.left,h]
      · obtain ⟨d,O,C,v,he,hp,hs⟩ := ihl hn
        exact ⟨d,(Context.left hr r).comp O,C,v,by simp [Context.comp,Context.left,he],hp,by simp [Tree.size]; omega⟩
    · rcases h with ha|hn
      · obtain ⟨C,v,h⟩ := path_context r a ha
        refine ⟨a,Context.id a,(Context.right hr l).comp C,v,?_,?_,?_⟩
        · simp [Context.id,Context.comp,Context.right,h]
        · simp [Context.comp,Context.right,l.word_length]; have hh := l.size_pos; omega
        · simp [Context.comp,Context.right,h]
      · obtain ⟨d,O,C,v,he,hp,hs⟩ := ihr hn
        exact ⟨d,(Context.right hr l).comp O,C,v,by simp [Context.comp,Context.right,he],hp,by simp [Tree.size]; omega⟩

theorem large_context {rules : List Rule} {a q : Nat} (t : Tree rules a)
    (hv : ∀ r∈rules, ValidRule q r) (ht : 2^q<t.size) :
    ∃ b,∃ (O : Context (rules:=rules) a b) (C : Context (rules:=rules) b b) (v : Tree rules b),
      O.fill (C.fill v)=t ∧ 0<C.pre.length+C.post.length ∧ (C.fill v).size≤2^(q+1) := by
  induction t with
  | leaf => simp [Tree.size] at ht
  | @branch a b c hr l r ihl ihr =>
    by_cases hl : 2^q<l.size
    · obtain ⟨d,O,C,v,he,hp,hs⟩ := ihl hl
      exact ⟨d,(Context.left hr r).comp O,C,v,by simp [Context.comp,Context.left,he],hp,hs⟩
    by_cases hr' : 2^q<r.size
    · obtain ⟨d,O,C,v,he,hp,hs⟩ := ihr hr'
      exact ⟨d,(Context.right hr l).comp O,C,v,by simp [Context.comp,Context.right,he],hp,hs⟩
    have hn : ¬(Tree.branch hr l r).path.Nodup := by
      intro hd
      have hsub : (Tree.branch hr l r).path.toFinset ⊆ Finset.range q := by
        intro b hb
        exact Finset.mem_range.mpr (Tree.path_valid _ hv b (List.mem_toFinset.mp hb))
      have hlen : (Tree.branch hr l r).path.length≤q := by
        simpa [List.toFinset_card_of_nodup hd] using Finset.card_le_card hsub
      exact (Nat.not_lt_of_ge ((Tree.path_bound _).trans (Nat.pow_le_pow_right (by decide : 0<2) hlen))) ht
    obtain ⟨d,O,C,v,he,hp,hs⟩ := repeated_context _ hn
    refine ⟨d,O,C,v,he,hp,?_⟩
    simp only [Tree.size,Nat.pow_succ] at hs ⊢
    omega

def repeatWord (s : List Bool) : Nat→List Bool
  | 0=>[]
  | k+1=>s++repeatWord s k

theorem repeatWord_right (s : List Bool) (k : Nat) :
    repeatWord s k++s=repeatWord s (k+1) := by
  induction k with
  | zero=>simp [repeatWord]
  | succ k ih=>simp [repeatWord,List.append_assoc,ih]

def iterate {rules : List Rule} {b : Nat} (C : Context (rules:=rules) b b) (t : Tree rules b) : Nat→Tree rules b
  | 0=>t
  | k+1=>C.fill (iterate C t k)

theorem iterate_word {rules : List Rule} {b : Nat} (C : Context (rules:=rules) b b) (t : Tree rules b) (k : Nat) :
    (iterate C t k).word=repeatWord C.pre k++t.word++repeatWord C.post k := by
  induction k with
  | zero=>simp [iterate,repeatWord]
  | succ k ih =>
    rw [iterate,C.exactWord,ih,repeatWord]
    rw [← repeatWord_right C.post k]
    simp [List.append_assoc]

theorem full_standard_pumping {rules : List Rule} {a q : Nat} {w : List Bool}
    (hv : ∀ r∈rules,ValidRule q r) (hw : Derive rules a w) (h : 2^(q+1)≤w.length) :
    ∃ u v x y z : List Bool, w=u++v++x++y++z ∧
      0<v.length+y.length ∧ v.length+x.length+y.length≤2^(q+1) ∧
      ∀ k,Derive rules a (u++repeatWord v k++x++repeatWord y k++z) := by
  obtain ⟨t,rfl⟩ := fromDerive hw
  rw [t.word_length,Nat.pow_succ] at h
  have hp : 0<2^q := Nat.pow_pos (by decide)
  obtain ⟨b,O,C,v,he,hpos,hs⟩ := large_context t hv (by omega)
  refine ⟨O.pre,C.pre,v.word,C.post,O.post,?_,hpos,?_,?_⟩
  · rw [← he,O.exactWord,C.exactWord]; simp [List.append_assoc]
  · rw [← Tree.word_length,C.exactWord] at hs
    simpa [Nat.add_assoc] using hs
  · intro k
    have H := (O.fill (iterate C v k)).toDerive
    rw [O.exactWord,iterate_word] at H
    simpa [List.append_assoc] using H

#print axioms path_context
#print axioms repeated_context
#print axioms large_context
#print axioms repeatWord_right
#print axioms iterate_word
#print axioms full_standard_pumping
end ATG.PaperIPumpingContext1072
