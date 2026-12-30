import PaperII
namespace ATG.PaperII.LocalChain2766
/-- Same physical two-literal clause regardless of sign assignment.
Duplicates are permitted in historical raw syntax. -/
def slot (i:Nat)(a:Option Bool):List Literal :=
  match a with
  | none=>[⟨i,true⟩,⟨i,false⟩]
  | some b=>[⟨i,b⟩,⟨i,b⟩]

theorem slot_width (i:Nat)(a:Option Bool):clauseWidth (slot i a)=i+1:=by
  cases a <;> simp [slot,clauseWidth]

theorem slot_size (i:Nat)(a:Option Bool):
    (encodeClause (slot i a)).length=(encodeClause (slot i none)).length:=by
  cases a with
  | none=>rfl
  | some b=>cases b <;> simp [slot,encodeClause,encodeLiteral,tokenOpen,tokenClose,tokenPos,tokenNeg,tokenStroke,tokenEnd]

theorem slot_none_true (w:Word)(i:Nat)(b:Bool)(h:w[i]?=some b):
    (slot i none).any (litTrue w)=true:=by
  cases b <;> simp [slot,litTrue,h]

theorem slot_some_exact (w:Word)(i:Nat)(b v:Bool)(h:w[i]?=some v):
    (slot i (some b)).any (litTrue w)=(v==b):=by
  cases b <;> cases v <;> simp [slot,litTrue,h]

def states (F:CNF)(m k:Nat)(w:Word):CNF :=
  F++(List.range m).map (fun i=>slot i (if i<k then w[i]? else none))

theorem states_size (F:CNF)(m k l:Nat)(w v:Word):
    (encodeCNF (states F m k w)).length=(encodeCNF (states F m l v)).length:=by
  unfold states encodeCNF
  simp only [List.map_append,List.flatten_append,List.length_append,List.map_map]
  have hh:∀ L:List Nat,
      ((L.map (fun i=>encodeClause (slot i (if i<k then w[i]? else none)))).flatten).length =
      ((L.map (fun i=>encodeClause (slot i (if i<l then v[i]? else none)))).flatten).length:=by
    intro L
    induction L with
    | nil=>rfl
    | cons i L ih=>
      simp only [List.map_cons,List.flatten_cons,List.length_append,ih]
      rw [slot_size i (if i<k then w[i]? else none), slot_size i (if i<l then v[i]? else none)]
  exact congrArg (fun s=>(F.map encodeClause).flatten.length+s+1) (hh (List.range m))

/-- One-sided local soundness of each branch is sufficient, no assumption
of a globally provable SAT-decision equivalence. -/
theorem propagate (d:Nat→Bool)(m:Nat)
    (step:∀ k<m,d (k+1)=true→d k=true)(hend:d m=true):d 0=true:=by
  induction m generalizing d with
  | zero=>exact hend
  | succ m ih=>
    exact ih d (fun k hk=>step k (by omega)) (step m (by omega) hend)

theorem sound_local (d:Nat→Word→Bool)(V:Word→Bool)(m:Nat)
    (step:∀ w k,k<m→d (k+1) w=true→d k w=true)
    (terminal:∀ w,V w=true→d m w=true)
    (root:∀ w,d 0 w=false):
    ∀ w,V w=false:=by
  intro w
  cases h:V w
  · rfl
  · have hc:=propagate (fun k=>d k w) m (step w) (terminal w h)
    change d 0 w=true at hc
    rw [root w] at hc
    contradiction

#print axioms slot_width
#print axioms slot_size
#print axioms slot_none_true
#print axioms slot_some_exact
#print axioms states_size
#print axioms propagate
#print axioms sound_local
end ATG.PaperII.LocalChain2766
