import Std
namespace D2674
abbrev Endo (Q:Type) := Q→Q
def thenE {Q} (a b:Endo Q):Endo Q:=fun q=>b (a q)
def prod {Q}:List (Endo Q)→Endo Q
  | []=>id
  | a::as=>thenE a (prod as)

theorem prod_append {Q} (a b:List (Endo Q)) :
    prod (a++b)=thenE (prod a) (prod b) := by
  induction a with
  | nil=>rfl
  | cons x xs ih=>simp only [List.cons_append,prod,ih];rfl

def reading {Q} (T:Bool→Endo Q) (A:Endo Q):List Bool→Endo Q
  | []=>A
  | x::xs=>reading T (thenE A (T x)) xs

def double {Q} (A:Endo Q):Endo Q:=thenE A A

def words:Nat→List (List Bool)
  | 0=>[[]]
  | n+1=>(words n).map (true::·)++(words n).map (false::·)

def block {Q} (T:Bool→Endo Q):Nat→Endo Q→Endo Q
  | 0,A=>double A
  | n+1,A=>thenE (block T n (thenE A (T true))) (block T n (thenE A (T false)))

-- Exact block products of repeated words, for an arbitrary
-- (even noninvertible) finite automaton transition transformation.
theorem block_exact {Q} (T:Bool→Endo Q) (d:Nat) (A:Endo Q) :
    block T d A=prod ((words d).map (fun w=>double (reading T A w))) := by
  induction d generalizing A with
  | zero=>rfl
  | succ d ih=>
    simp only [block,words,List.map_append,List.map_map,Function.comp_def,reading,prod_append,ih]

-- Restrict to suffix words lexicographically at least the given
-- padded lower boundary. List order is descending binary order.
def geWords : List Bool→List (List Bool)
  | []=>[[]]
  | true::xs=>(geWords xs).map (true::·)
  | false::xs=>(words xs.length).map (true::·)++(geWords xs).map (false::·)

def geBlock {Q} (T:Bool→Endo Q):List Bool→Endo Q→Endo Q
  | [],A=>double A
  | true::xs,A=>geBlock T xs (thenE A (T true))
  | false::xs,A=>thenE (block T xs.length (thenE A (T true))) (geBlock T xs (thenE A (T false)))

theorem geBlock_exact {Q} (T:Bool→Endo Q) (lo:List Bool) (A:Endo Q) :
    geBlock T lo A=prod ((geWords lo).map (fun w=>double (reading T A w))) := by
  induction lo generalizing A with
  | nil=>rfl
  | cons b xs ih=>
    cases b <;> simp only [geBlock,geWords,List.map_append,List.map_map,Function.comp_def,reading,prod_append,block_exact,ih]

-- Composition is associative without any inverse assumption.
theorem then_assoc {Q} (a b c:Endo Q) : thenE (thenE a b) c=thenE a (thenE b c):=rfl

#print axioms prod_append
#print axioms block_exact
#print axioms geBlock_exact
#print axioms then_assoc
end D2674
