import Std
namespace D2682
abbrev Endo (Q:Type):=Q→Q
def thenE {Q} (a b:Endo Q):Endo Q:=fun q=>b (a q)
def prod {Q}:List (Endo Q)→Endo Q
  | []=>id
  | a::as=>thenE a (prod as)
theorem prod_append {Q} (a b:List (Endo Q)):
    prod (a++b)=thenE (prod a) (prod b):=by
  induction a with
  | nil=>rfl
  | cons x xs ih=>simp only [List.cons_append,prod,ih];rfl

def reading {Q}(T:Bool→Endo Q)(A:Endo Q):List Bool→Endo Q
  | []=>A
  | x::xs=>reading T (thenE A (T x)) xs
def double {Q}(A:Endo Q):Endo Q:=thenE A A
def words:Nat→List (List Bool)
  | 0=>[[]]
  | n+1=>(words n).map (true::·)++(words n).map (false::·)
def block {Q}(T:Bool→Endo Q):Nat→Endo Q→Endo Q
  | 0,A=>double A
  | n+1,A=>thenE (block T n (thenE A (T true))) (block T n (thenE A (T false)))
theorem block_exact {Q}(T:Bool→Endo Q)(d:Nat)(A:Endo Q):
    block T d A=prod ((words d).map (fun w=>double (reading T A w))):=by
  induction d generalizing A with
  | zero=>rfl
  | succ d ih=>simp only [block,words,List.map_append,List.map_map,Function.comp_def,reading,prod_append,ih]

-- Descending suffixes at most the selected upper-bound word.
def leWords : List Bool→List (List Bool)
  | []=>[[]]
  | false::xs=>(leWords xs).map (false::·)
  | true::xs=>(leWords xs).map (true::·)++(words xs.length).map (false::·)

def leBlock {Q}(T:Bool→Endo Q):List Bool→Endo Q→Endo Q
  | [],A=>double A
  | false::xs,A=>leBlock T xs (thenE A (T false))
  | true::xs,A=>thenE (leBlock T xs (thenE A (T true))) (block T xs.length (thenE A (T false)))

theorem leBlock_exact {Q}(T:Bool→Endo Q)(hi:List Bool)(A:Endo Q):
    leBlock T hi A=prod ((leWords hi).map (fun w=>double (reading T A w))):=by
  induction hi generalizing A with
  | nil=>rfl
  | cons b xs ih=>
    cases b <;> simp only [leBlock,leWords,List.map_append,List.map_map,Function.comp_def,reading,prod_append,block_exact,ih]

-- A one-mark split is exactly prefix transition, mark, suffix.
theorem marked_split {Q} (a b:List (Endo Q))(t:Endo Q):
    prod (a++[t]++b)=thenE (thenE (prod a) t) (prod b):=by
  rw [prod_append,prod_append]
  rfl

-- Output of a forward machine, scanned by another machine backward.
def emitWord {F A}(step:F→A→F)(emit:F→Bool)(f:F):List A→List Bool
  | []=>[]
  | a::as=>emit (step f a)::emitWord step emit (step f a) as
def backProduct {B}(T:Bool→Endo B):List Bool→Endo B
  | []=>id
  | b::bs=>thenE (backProduct T bs) (T b)
def cascadeAccum {F A B}(step:F→A→F)(emit:F→Bool)(T:Bool→Endo B)
    (f:F)(R:Endo B):List A→Endo B
  | []=>R
  | a::as=>cascadeAccum step emit T (step f a) (thenE (T (emit (step f a))) R) as

theorem cascade_exact {F A B}(step:F→A→F)(emit:F→Bool)(T:Bool→Endo B)
    (f:F)(R:Endo B)(xs:List A):
    cascadeAccum step emit T f R xs=thenE (backProduct T (emitWord step emit f xs)) R:=by
  induction xs generalizing f R with
  | nil=>rfl
  | cons a xs ih=>simp only [cascadeAccum,emitWord,backProduct,ih];rfl

#print axioms prod_append
#print axioms block_exact
#print axioms leBlock_exact
#print axioms marked_split
#print axioms cascade_exact
end D2682
