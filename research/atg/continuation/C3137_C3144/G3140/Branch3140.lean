import ERAlias3116
namespace G3140
open ATG.PaperII Root3111 G3116

/-- A literal source decision tree may inspect different actual circuit
    coordinates on different paths. A path records only visited tests. -/
inductive Tree where
  | leaf : Nat→Tree
  | branch : Literal→Tree→Tree→Tree
def Tree.run (a:Word):Tree→Nat
  | .leaf n => n
  | .branch p t f => if litTrue a p then run a t else run a f

inductive Path : Tree→Clause→Nat→Prop where
  | leaf (n:Nat):Path (.leaf n) [] n
  | yes {p:Literal}{t f:Tree}{S:Clause}{n:Nat} :
    Path t S n → Path (.branch p t f) (p::S) n
  | no {p:Literal}{t f:Tree}{S:Clause}{n:Nat} :
    Path f S n → Path (.branch p t f) (neg p::S) n

theorem path_run (a:Word){T:Tree}{S:Clause}{n:Nat}
    (h:Path T S n)(bd:∀ l∈S,l.zeroBasedName<a.length)(hs:Assigned a S):
    T.run a=n := by
  induction h with
  | leaf n => rfl
  | @yes p t f S n ht ih =>
    have hp:=hs p (by simp)
    simp only [Tree.run,hp,if_true]
    exact ih (fun l hl=>bd l (by simp [hl])) (fun l hl=>hs l (by simp [hl]))
  | @no p t f S n ht ih =>
    have hb:p.zeroBasedName<a.length:=bd (neg p) (by simp)
    have hf:litTrue a p=false:=(neg_true_iff a p hb).mp (hs (neg p) (by simp))
    simp only [Tree.run,hf,if_false]
    exact ih (fun l hl=>bd l (by simp [hl])) (fun l hl=>hs l (by simp [hl]))

/-- The miter may prove each visited branch literal and each output guard
    from only paid cheap observation units, not from an off-path trace. -/
theorem certified_literals (D:CNF)(O V:Clause)(a:Word)
    (hD:Selector.bodyTrue D a)(hO:Assigned a O)
    (cert:∀ v∈V,∃ n,n≤a.length∧
      Bounded (obligation (D++O.map (fun l=>[l])) [v]) n ∧
      ERRefute (obligation (D++O.map (fun l=>[l])) [v]) n):
    Assigned a V := by
  have hb0:Selector.bodyTrue (D++O.map (fun l=>[l])) a := by
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · exact hD c hc
    · obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hc
      exact ⟨l,by simp,hO l hl⟩
  intro v hv
  obtain ⟨n,hn,hb,hr⟩:=cert v hv
  obtain ⟨l,hl,ht⟩:=er_entails _ [v] n a hn hb hb0 hr
  simp at hl
  simpa [hl] using ht

theorem certified_path (D:CNF)(O S V:Clause)(a:Word)
    (T:Tree)(n:Nat)(path:Path T S n)
    (bd:∀ l∈S,l.zeroBasedName<a.length)
    (hD:Selector.bodyTrue D a)(hO:Assigned a O)
    (cert:∀ v∈S++V,∃ n,n≤a.length∧
      Bounded (obligation (D++O.map (fun l=>[l])) [v]) n ∧
      ERRefute (obligation (D++O.map (fun l=>[l])) [v]) n):
    T.run a=n ∧ Assigned a V := by
  have H:=certified_literals D O (S++V) a hD hO cert
  exact ⟨path_run a path bd (fun l hl=>H l (List.mem_append_left _ hl)),
    fun l hl=>H l (List.mem_append_right _ hl)⟩

#print axioms path_run
#print axioms certified_literals
#print axioms certified_path
end G3140
