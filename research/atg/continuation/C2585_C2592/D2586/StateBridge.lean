import PackedOccurrence
import NativeRange
namespace D2586
open NativeERSound2537
open D2570
-- State records carry the live variable bound and actual occurrence count,
-- not an untrusted number claimed by each line.
structure State where
  variables : Nat
  count : Nat
  db : Nat
deriving Repr

def represents (B:Nat)(n:Nat)(db:List Clause)(rows:List Nat)(st:State):Prop:=
  DenseDB B db rows ∧ st.variables=n ∧ st.count=db.length ∧ st.db=pack (B^4) rows

def initial (B n:Nat)(db:List Clause):State:=
  ⟨n,db.length,pack (B^4) (db.map clauseMask)⟩

def append (B:Nat)(st:State)(row:Nat):State:=
  ⟨st.variables,st.count+1,st.db+row*(B^4)^st.count⟩
def extension (B:Nat)(st:State)(r0 r1 r2:Nat):State:=
  let t:=append B (append B (append B st r0) r1) r2
  ⟨t.variables+1,t.count,t.db⟩

theorem initial_represents {B n:Nat}(hB:1<B)(db:List Clause)
    (H:∀ C∈db,clauseMask C<B):
  represents B n db (db.map clauseMask) (initial B n db):=by
  exact ⟨dense_init hB db H,rfl,rfl,rfl⟩

theorem append_represents {B n db rows st}
    (H:represents B n db rows st)(C:Clause)(r:Nat)
    (hr:r<B^4)(hC:digit B r 0=clauseMask C):
  represents B n (db++[C]) (rows++[r]) (append B st r):=by
  obtain ⟨hd,hn,hk,hq⟩:=H
  refine ⟨dense_append hd C r hr hC,hn,?_,?_⟩
  · simp [append,hk]
  · simp [append,hq,hk,pack_append,hd.1]

theorem extension_represents {B n db rows st}
    (H:represents B n db rows st)(a b:Lit)(r0 r1 r2:Nat)
    (h0:r0<B^4)(h1:r1<B^4)(h2:r2<B^4)
    (hc0:digit B r0 0=clauseMask [(n+1,false),a])
    (hc1:digit B r1 0=clauseMask [(n+1,false),b])
    (hc2:digit B r2 0=clauseMask [(n+1,true),NativeERSound2537.flip a,NativeERSound2537.flip b]):
  represents B (n+1) (db++D2578.extClauses (n+1) a b)
      (rows++[r0,r1,r2]) (extension B st r0 r1 r2):=by
  have H0:=append_represents H _ _ h0 hc0
  have H1:=append_represents H0 _ _ h1 hc1
  have H2:=append_represents H1 _ _ h2 hc2
  obtain ⟨hd,hn,hk,hq⟩:=H2
  refine ⟨?_,?_,?_,?_⟩
  · simpa [D2578.extClauses,List.append_assoc] using hd
  · simp [extension,hn]
  · simpa [extension,D2578.extClauses,List.append_assoc] using hk
  · simpa [extension,List.append_assoc] using hq

theorem state_lookup {B n db rows st}(H:represents B n db rows st)
    {i C}(h:db[i]?=some C):
    digit B (digit (B^4) st.db i) 0=clauseMask C:=by
  rw [H.2.2.2]
  exact dense_lookup H.1 h

theorem state_bound {B n db rows st}(hB:0<B)
    (H:represents B n db rows st):
    st.db<(B^4)^st.count:=by
  rw [H.2.2.2,H.2.2.1,H.1.1]
  exact pack_bound (Nat.pow_pos hB) (dense_row_bound H.1)

/-- Source initialization is tied to the actual raw parser, not an
    arbitrary clause database. It is still an external standard
    operation; compiling parseRaw into the object language is separate. -/
def sourceInitial (w:Nat)(raw:Word):Option State:=do
  let db←parseRaw raw
  let n:=maxVar db
  if db.all (bounded n) && decide (2*(n+1)≤w) then
    some (initial (2^w) n db)
  else none

theorem sourceInitial_exact (w:Nat)(raw:Word)(db:List Clause)
    (hp:parseRaw raw=some db)(hbd:db.all (bounded (maxVar db))=true)
    (hw:2*(maxVar db+1)≤w):
    sourceInitial w raw=some (initial (2^w) (maxVar db) db) ∧
    represents (2^w) (maxVar db) db (db.map clauseMask)
      (initial (2^w) (maxVar db) db) :=by
  refine ⟨by simp [sourceInitial,hp,hw];exact List.all_eq_true.mp hbd,?_⟩
  have h2:1<2^w:=by
    have he:0<w:=by omega
    exact Nat.one_lt_two_pow (by omega)
  apply initial_represents h2
  intro C hC
  apply mask_bound
  intro p hp
  have h:=bounded_mem (List.all_eq_true.mp hbd C hC) hp
  have hj: D2578.literalOK (maxVar db) (index p):=(D2578.literalOK_iff _ _).mpr h
  unfold D2578.literalOK at hj
  omega

#print axioms sourceInitial_exact
#print axioms initial_represents
#print axioms append_represents
#print axioms extension_represents
#print axioms state_lookup
#print axioms state_bound
end D2586
