import Std
namespace ATG.G2748.DFS

-- Rooted DFS syntax: repeated gates are references to already discovered
-- labels; first visits emit a binary NEW node. Each gate visited once.
inductive Tree
  | ref (id:Nat)
  | new (a b:Tree)

def nodes : Tree→Nat
  | .ref _=>0
  | .new a b=>1+nodes a+nodes b

def refs : Tree→Nat
  | .ref _=>1
  | .new a b=>refs a+refs b

def tags : Tree→List Bool
  | .ref _=>[false]
  | .new a b=>true::(tags a++tags b)

def labels : Tree→List Nat
  | .ref i=>[i]
  | .new a b=>labels a++labels b

theorem refs_exact (t:Tree):refs t=nodes t+1:=by induction t <;> simp_all [refs,nodes] <;> omega

theorem tags_exact (t:Tree):(tags t).length=2*nodes t+1:=by induction t <;> simp_all [tags,nodes] <;> omega

theorem labels_exact (t:Tree):(labels t).length=refs t:=by induction t <;> simp_all [labels,refs]

-- Serialization has enough delimiters to reconstruct syntax uniquely.
-- Parsing consumes exactly the preorder tags and ref indices.
def parse : Nat→List Bool→List Nat→Option (Tree×List Bool×List Nat)
  | 0,_,_=>none
  | _+1,false::bs,i::is=>some (.ref i,bs,is)
  | fuel+1,true::bs,is=>do
      let (a,bs',is')←parse fuel bs is
      let (b,bs'',is'')←parse fuel bs' is'
      pure (.new a b,bs'',is'')
  | _+1,_,_=>none

theorem parse_exact (t:Tree)(fuel:Nat)(h:(tags t).length≤fuel)(bs:List Bool)(ls:List Nat):
    parse fuel (tags t++bs) (labels t++ls)=some (t,bs,ls):=by
  induction t generalizing fuel bs ls with
  | ref i=>cases fuel <;> simp_all [tags,labels,parse]
  | new a b ha hb=>
    cases fuel with
    | zero=>simp [tags] at h
    | succ u=>
      have h1:(tags a).length≤u:=by simp [tags] at h;omega
      have h2:(tags b).length≤u:=by simp [tags] at h;omega
      simp only [tags,labels,List.cons_append,List.append_assoc,parse]
      rw [ha u h1 (tags b++bs) (labels b++ls)]
      simp only [Bind.bind,Option.bind]
      rw [hb u h2 bs ls]
      rfl

theorem encoding_injective (a b:Tree)(ht:tags a=tags b)(hl:labels a=labels b):a=b:=by
  have h1:=parse_exact a (tags a).length (by omega) [] []
  have h2:=parse_exact b (tags b).length (by omega) [] []
  rw [ht,hl] at h1
  rw [h2] at h1
  cases h1;rfl

#print axioms refs_exact
#print axioms tags_exact
#print axioms labels_exact
#print axioms parse_exact
#print axioms encoding_injective
end ATG.G2748.DFS
