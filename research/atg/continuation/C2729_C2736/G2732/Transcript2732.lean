import Std
namespace ATG.G2732.Transcript

variable {A B:Type}
/-- General code-sensitive finite KPT source. Term procedures can depend on
all actual previous raw preimages. The menu only needs to include moves
on genuine legal histories; irrelevant guesses can be discarded. -/
def Legal (g:A→B) : List A→List (List A→B)→Prop
  | _,[]=>True
  | cs,f::fs=>∃ c:A,g c=f cs ∧ Legal g (cs++[c]) fs

def valid (g:A→B) (cs:List A) : List (List A→B)→Prop
  | []=>cs=[]
  | f::fs=>∃ init c,cs=init++[c] ∧ valid g init fs ∧ g c=f init

-- Reached-prefix menu property parametrized by actual history eligibility.
def Covered (g:A→B)(cs:List A)(menu:List B) : List (List A→B)→Prop
  | []=>True
  | f::fs=>f cs∈menu ∧ ∀ c:A,g c=f cs→Covered g (cs++[c]) menu fs

theorem all_menu_refute (g:A→B)(cs:List A)(menu:List B)(fs:List (List A→B))
    (cov:Covered g cs menu fs)(inside:∀ y∈menu,∃ c:A,g c=y):Legal g cs fs:=by
  induction fs generalizing cs with
  | nil=>trivial
  | cons f fs ih=>
    obtain ⟨hy,hc⟩:=cov
    obtain ⟨c,hgc⟩:=inside _ hy
    exact ⟨c,hgc,ih (cs++[c]) (hc c hgc)⟩

theorem winner_menu_avoid (g:A→B)(menu:List B)(fs:List (List A→B))
    (cov:Covered g [] menu fs)(win:¬Legal g [] fs):
    ∃ y∈menu,¬∃ c:A,g c=y:=by
  classical
  apply Classical.byContradiction;intro h
  apply win (all_menu_refute g [] menu fs cov ?_)
  intro y hy; apply Classical.byContradiction;intro hn
  exact h ⟨y,hy,hn⟩

/-- Enumerate fixed budget binary label transcripts; terminal outputs
can depend on entire prior label string, not just a fixed set of bits. -/
def labels : Nat→List (List Bool)
  | 0=>[[]]
  | n+1=> (labels n).map (false::·) ++ (labels n).map (true::·)

theorem labels_count (n:Nat):(labels n).length=2^n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [labels,ih,Nat.pow_succ];omega

theorem labels_mem (bs:List Bool):bs∈labels bs.length:=by
  induction bs with
  | nil=>simp [labels]
  | cons b bs ih=>cases b <;> simp [labels,ih]

def enumerate (run:List Bool→List B)(n:Nat):List B:=(labels n).flatMap run

theorem enumerate_covers (run:List Bool→List B)(b:Nat)(bs:List Bool)(hb:bs.length=b)
    (y:B)(hy:y∈run bs):y∈enumerate run b:=by
  apply List.mem_flatMap.mpr
  refine ⟨bs,?_,hy⟩;rw [←hb];exact labels_mem bs

theorem flat_size (run:List Bool→List B)(xs:List (List Bool))(q:Nat)(h:∀ bs, (run bs).length≤q):
    (xs.flatMap run).length≤q*xs.length:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ];have hx:=h x;omega

theorem menu_count (run:List Bool→List B)(b q:Nat)(h:∀ bs,(run bs).length≤q):
    (enumerate run b).length≤q*2^b:=by
  unfold enumerate
  have hl:=flat_size run (labels b) q h
  rw [labels_count] at hl;exact hl

#print axioms all_menu_refute
#print axioms winner_menu_avoid
#print axioms labels_count
#print axioms labels_mem
#print axioms enumerate_covers
#print axioms menu_count
end ATG.G2732.Transcript
