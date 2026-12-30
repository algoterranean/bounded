import NativeDense
namespace D2570
open NativeERSound2537

def pack (B:Nat):List Nat→Nat
  | []=>0
  | a::as=>a+B*pack B as
def digit (B q i:Nat):Nat:=(q/B^i)%B

theorem digit_zero (B a q:Nat)(ha:a<B):
  digit B (a+B*q) 0=a:=by
  simp [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

theorem digit_succ (B a q i:Nat)(ha:a<B):
  digit B (a+B*q) (i+1)=digit B q i:=by
  unfold digit
  rw [Nat.pow_succ,Nat.mul_comm (B^i) B,←Nat.div_div_eq_div_mul]
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt ha,Nat.zero_add]

-- Occurrence indices, not a set of rows. In particular equal duplicate
-- clauses at different raw-CNF positions retain distinct valid references.
theorem pack_digit {B:Nat}{as:List Nat}{i a:Nat}
    (h:as[i]?=some a)(H:∀ b∈as,b<B):
  digit B (pack B as) i=a:=by
  induction as generalizing i with
  | nil=>simp at h
  | cons b bs ih=>
    have hb:=H b (by simp)
    cases i with
    | zero=>simp at h;subst a;exact digit_zero _ _ _ hb
    | succ i=>
      rw [pack,digit_succ _ _ _ _ hb]
      exact ih (by simpa using h) (fun c hc=>H c (by simp [hc]))

theorem pack_append (B:Nat)(as:List Nat)(a:Nat):
  pack B (as++[a])=pack B as+a*B^as.length:=by
  induction as with
  | nil=>simp [pack]
  | cons b bs ih=>
    simp only [List.cons_append,pack,List.length_cons,ih,Nat.mul_add,Nat.pow_succ]
    rw [Nat.add_assoc,Nat.mul_comm B (a*B^bs.length),←Nat.mul_assoc]

theorem pack_bound {B:Nat}{as:List Nat}(_hB:0<B)
    (H:∀ b∈as,b<B):pack B as<B^as.length:=by
  induction as with
  | nil=>simp [pack]
  | cons a as ih=>
    have ha:=H a (by simp)
    have ht:=ih (fun b hb=>H b (by simp [hb]))
    have h1:B*(pack B as+1)≤B*B^as.length :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.mul_add,Nat.mul_one] at h1
    simp only [pack,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm (B^as.length) B]
    omega

def encodeRow (B a i j p:Nat):Nat:=a+B*(i+B*(j+B*p))

theorem encodeRow_field0 {B a i j p:Nat}(ha:a<B):
    digit B (encodeRow B a i j p) 0=a:=digit_zero _ _ _ ha
theorem encodeRow_field1 {B a i j p:Nat}(ha:a<B)(hi:i<B):
    digit B (encodeRow B a i j p) 1=i:=by
  unfold encodeRow
  rw [digit_succ _ _ _ _ ha,digit_zero _ _ _ hi]
theorem encodeRow_field2 {B a i j p:Nat}(ha:a<B)(hi:i<B)(hj:j<B):
    digit B (encodeRow B a i j p) 2=j:=by
  unfold encodeRow
  rw [digit_succ _ _ _ _ ha,digit_succ _ _ _ _ hi,digit_zero _ _ _ hj]
theorem encodeRow_field3 {B a i j p:Nat}(ha:a<B)(hi:i<B)(hj:j<B)(hp:p<B):
    digit B (encodeRow B a i j p) 3=p:=by
  unfold encodeRow
  rw [digit_succ _ _ _ _ ha,digit_succ _ _ _ _ hi,digit_succ _ _ _ _ hj]
  simp [digit,Nat.mod_eq_of_lt hp]

theorem encodeRow_bound {B a i j p:Nat}(ha:a<B)(hi:i<B)(hj:j<B)(hp:p<B):
  encodeRow B a i j p<B^4:=by
  have he:encodeRow B a i j p=pack B [a,i,j,p]:=by simp [encodeRow,pack]
  rw [he]
  exact pack_bound (by omega) (by intro q h;simp at h;rcases h with rfl|rfl|rfl|rfl <;> assumption)

-- Every original DB occurrence corresponds to one dense row. A native
-- extension has exactly three DB clauses, thus three rows (not one).
def DenseDB (B:Nat)(db:List Clause)(rows:List Nat):Prop:=
  db.length=rows.length ∧
  ∀ (i:Nat) (C:Clause),db[i]?=some C →
    ∃ r,rows[i]?=some r ∧ r<B^4 ∧ digit B r 0=clauseMask C

theorem dense_init {B:Nat}(hB:1<B)(db:List Clause)
    (H:∀ C∈db,clauseMask C<B):
    DenseDB B db (db.map clauseMask):=by
  refine ⟨by simp,?_⟩
  intro i C h
  have hC:=H C (List.getElem?_eq_some_iff.mp h |>.elim fun hi he=>he ▸ List.getElem_mem hi)
  refine ⟨clauseMask C,by simp [List.getElem?_map,h],?_,?_⟩
  · have hh:B≤B^4:=by
      have hr:=Nat.pow_le_pow_right (n:=B) (by omega:0<B) (by decide:1≤4)
      simpa using hr
    exact Nat.lt_of_lt_of_le hC hh
  · simp [digit,Nat.mod_eq_of_lt hC]

theorem dense_row_bound {B db rows}(H:DenseDB B db rows):
  ∀ r∈rows,r<B^4:=by
  intro r hr
  obtain ⟨j,hj,hEq⟩:= List.getElem_of_mem hr
  have hlen:=H.1; have hdb:j<db.length:=by omega
  have h:=H.2 j db[j] (by simp)
  obtain ⟨s,hs,hb,_⟩:=h
  have he:rows[j]?=some r:=List.getElem?_eq_some_iff.mpr ⟨hj,hEq⟩
  rw [he] at hs
  cases hs;exact hb

theorem dense_lookup {B db rows}(H:DenseDB B db rows)
    {i C}(h:db[i]?=some C):
  digit B (digit (B^4) (pack (B^4) rows) i) 0=clauseMask C:=by
  obtain ⟨r,hr,_,he⟩:=H.2 i C h
  rw [pack_digit hr (dense_row_bound H),he]

theorem dense_append {B db rows}(H:DenseDB B db rows)
    (C:Clause)(r:Nat)(hr:r<B^4)(h:digit B r 0=clauseMask C):
  DenseDB B (db++[C]) (rows++[r]):=by
  refine ⟨by simp [H.1],?_⟩
  intro i D hD
  by_cases hi:i<db.length
  · have he:db[i]?=some D:=by simpa [List.getElem?_append,hi] using hD
    obtain ⟨u,hu,hb,hv⟩:=H.2 i D he
    refine ⟨u,?_,hb,hv⟩
    have hlen:=H.1; have hi':i<rows.length:=by omega
    simpa [List.getElem?_append,hi'] using hu
  · have hi':i=db.length:=by
      have hlt:i<(db++[C]).length:=(List.getElem?_eq_some_iff.mp hD).choose
      simp at hlt;omega
    subst i
    have hEq:C=D:=by simpa using hD
    subst D
    refine ⟨r,?_,hr,h⟩
    rw [H.1]
    simp

/-- Fresh native extension inserts THREE consecutive clause occurrences,
    each with its own row. Preserve all prior reference indices and the
    subsequent native DB length. This is a numbering law; extension
    freshness check remains the imported native step guard. -/
theorem dense_extension {B n db rows z a b}
    (H:DenseDB B db rows)(hB:1<B)
    (_h:step (n,db) (.extension z a b)=some (z,db++[[(z,false),a],[(z,false),b],[(z,true),NativeERSound2537.flip a,NativeERSound2537.flip b]]))
    (h1:clauseMask [(z,false),a]<B)
    (h2:clauseMask [(z,false),b]<B)
    (h3:clauseMask [(z,true),NativeERSound2537.flip a,NativeERSound2537.flip b]<B):
    DenseDB B (db++[[(z,false),a],[(z,false),b],[(z,true),NativeERSound2537.flip a,NativeERSound2537.flip b]])
      (rows++[clauseMask [(z,false),a],clauseMask [(z,false),b],clauseMask [(z,true),NativeERSound2537.flip a,NativeERSound2537.flip b]]) :=by
  have lift (x:Nat)(hx:x<B):x<B^4:=by
    have hl:B≤B^4:=by
      simpa using Nat.pow_le_pow_right (n:=B) (by omega:0<B) (by decide:1≤4)
    exact Nat.lt_of_lt_of_le hx hl
  have hd (x:Nat)(hx:x<B):digit B x 0=x:=by simp [digit,Nat.mod_eq_of_lt hx]
  have H1:=dense_append H [(z,false),a] _ (lift _ h1) (hd _ h1)
  have H2:=dense_append H1 [(z,false),b] _ (lift _ h2) (hd _ h2)
  have H3:=dense_append H2 [(z,true),NativeERSound2537.flip a,NativeERSound2537.flip b] _ (lift _ h3) (hd _ h3)
  simpa [List.append_assoc] using H3

#print axioms dense_extension
#print axioms pack_digit
#print axioms pack_bound
#print axioms pack_append
#print axioms encodeRow_bound
#print axioms dense_init
#print axioms dense_lookup
#print axioms dense_append
end D2570
