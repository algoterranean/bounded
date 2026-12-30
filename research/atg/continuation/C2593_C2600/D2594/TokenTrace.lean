import MaskInsert
import RawDecode
import PackedOccurrence
namespace D2594
open NativeERSound2537 D2570

structure TState where
  mode : Nat
  name : Nat
  sign : Nat
  clause : Nat
  maximum : Nat
  count : Nat
  db : Nat
deriving Repr, DecidableEq

def ready (n k q:Nat):TState:=⟨0,0,0,0,n,k,q⟩
def inside (c n k q:Nat):TState:=⟨1,0,0,c,n,k,q⟩
def naming (j b c n k q:Nat):TState:=⟨2,j,b,c,n,k,q⟩
def bad : TState:=⟨3,0,0,0,0,0,0⟩
-- All numeric actions are total; rejects are absorbing. Width tests
-- belong to the formed paid transducer, proved separately.
def tokenStep (B:Nat)(st:TState)(t:Nat):TState:=
  if st.mode=0 then
    if t=0 then inside 0 st.maximum st.count st.db else bad
  else if st.mode=1 then
    if t=1 then ready st.maximum (st.count+1) (st.db+st.clause*B^st.count)
    else if t=2 then naming 0 1 st.clause st.maximum st.count st.db
    else if t=3 then naming 0 0 st.clause st.maximum st.count st.db
    else bad
  else if st.mode=2 then
    if t=4 then naming (st.name+1) st.sign st.clause st.maximum st.count st.db
    else if t=5 ∧ 0<st.name then
      inside (insert st.clause (2*st.name+st.sign)) (max st.maximum st.name) st.count st.db
    else bad
  else bad

def scan (B:Nat)(st:TState):List Nat→TState
  | []=>st
  | t::ts=>scan B (tokenStep B st t) ts

theorem scan_append (B:Nat)(st:TState)(a b:List Nat):
  scan B st (a++b)=scan B (scan B st a) b:=by
  induction a generalizing st with
  | nil=>rfl
  | cons t a ih=>simp [scan,ih]

theorem scan_name (B j b c n k q d:Nat):
  scan B (naming j b c n k q) (List.replicate d 4)=naming (j+d) b c n k q:=by
  induction d generalizing j with
  | zero=>simp [scan]
  | succ d ih=>
    rw [List.replicate_succ,scan]
    change scan B (naming (j+1) b c n k q) (List.replicate d 4)=_
    rw [ih,show j+1+d=j+(d+1) by omega]

theorem scan_literal (B c n k q:Nat)(p:Lit)(hp:0<p.1):
  scan B (inside c n k q) (literalTokens p)=
    inside (insert c (index p)) (max n p.1) k q:=by
  obtain ⟨v,b⟩:=p
  cases b
  · change scan B (inside c n k q) (3::List.replicate v 4++[5])=_
    change scan B (naming 0 0 c n k q) (List.replicate v 4++[5])=_
    rw [scan_append,scan_name]
    simp [scan,tokenStep,naming,inside,index,hp]
  · change scan B (inside c n k q) (2::List.replicate v 4++[5])=_
    change scan B (naming 0 1 c n k q) (List.replicate v 4++[5])=_
    rw [scan_append,scan_name]
    simp [scan,tokenStep,naming,inside,index,hp]

theorem scan_literals (B c n k q:Nat)(C:Clause)(hp:∀ p∈C,0<p.1):
  scan B (inside c n k q) (C.flatMap literalTokens)=
    inside (c ||| clauseMask C) (C.foldl (fun m p=>max m p.1) n) k q:=by
  induction C generalizing c n with
  | nil=>simp [scan,clauseMask]
  | cons p C ih=>
    simp only [List.flatMap_cons,List.foldl_cons,clauseMask]
    rw [scan_append,scan_literal _ _ _ _ _ _ (hp p (by simp)),
        ih _ _ (fun j hj=>hp j (by simp [hj])),insert_or,Nat.or_assoc]

theorem scan_clause (B n k q:Nat)(C:Clause)(hp:∀ p∈C,0<p.1):
  scan B (ready n k q) (0::clauseTokens C)=
    ready (C.foldl (fun m p=>max m p.1) n) (k+1) (q+clauseMask C*B^k):=by
  change scan B (inside 0 n k q) (C.flatMap literalTokens++[1])=_
  rw [scan_append,scan_literals _ _ _ _ _ _ hp]
  simp [scan,tokenStep,inside,ready]


theorem scan_db (B n:Nat)(old:List Nat)(db:List Clause)
    (hp:∀ C∈db,∀ p∈C,0<p.1):
  scan B (ready n old.length (pack B old)) (formulaTokens db)=
  ready (db.foldl (fun m c=>c.foldl (fun k p=>max k p.1) m) n)
    (old.length+db.length) (pack B (old++db.map clauseMask)):=by
  induction db generalizing n old with
  | nil=>simp [formulaTokens,scan]
  | cons C db ih=>
    simp only [formulaTokens,List.flatMap_cons,List.foldl_cons,List.length_cons,List.map_cons]
    rw [scan_append,scan_clause _ _ _ _ _ (hp C (by simp))]
    rw [←pack_append]
    have he:old.length+1=(old++[clauseMask C]).length:=by simp
    rw [he]
    have hh:=ih (C.foldl (fun m p=>max m p.1) n) (old++[clauseMask C])
      (fun D hd=>hp D (by simp [hd]))
    change scan B _ (formulaTokens db)=_
    rw [hh]
    simp [List.append_assoc,Nat.add_assoc,Nat.add_comm 1]

theorem native_raw_scan {raw:Word}{db:List Clause}(h:parseRaw raw=some db)(B:Nat):
  ∃ payload ts,unmark raw=some payload ∧ tokens payload=some ts ∧
    scan B (ready 0 0 0) ts=ready (maxVar db) db.length (pack B (db.map clauseMask)):=by
  obtain ⟨payload,hu,ht,hp⟩:=native_parse_tokens h
  refine ⟨payload,formulaTokens db,hu,ht,?_⟩
  have hh:=scan_db B 0 [] db hp
  simpa [maxVar,pack] using hh

#print axioms scan_name
#print axioms scan_literal
#print axioms scan_literals
#print axioms scan_clause
#print axioms scan_db
#print axioms native_raw_scan
end D2594
