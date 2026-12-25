import PaperIPrefixBudget
import PaperIIIV0MoreArith

/-! Fixed-token-record CNF padding and literal old-language address
functions. The two reserved false variables are forced by the two
unpadded unit clauses; no arbitrary prefix count is used. -/
set_option linter.unusedSimpArgs false
namespace PaperI.PrefixRecord
open ATG.PaperII PaperI.PrefixCNF

def shiftLit (l : Literal) : Literal := ⟨l.zeroBasedName+2,l.positive⟩
def shiftClause (c : List Literal) := c.map shiftLit
def shifted (f : CNF) := f.map shiftClause
def falseUnits : CNF := [[neg 0],[neg 1]]
def padClause (c : List Literal) (a b : Nat) : List Literal :=
  c ++ List.replicate a (pos 0) ++ List.replicate b (pos 1)

theorem pad_sat (v : Nat→Bool) (c : List Literal) (a b : Nat)
    (h0 : v 0=false) (h1 : v 1=false) :
    ClauseSat v (padClause c a b) ↔ ClauseSat v c := by
  unfold ClauseSat padClause
  simp only [List.mem_append]
  constructor
  · rintro ⟨l,(hc|ha)|hb,hl⟩
    · exact ⟨l,hc,hl⟩
    · have he : l=pos 0 := by simpa using (List.eq_of_mem_replicate ha)
      subst l;simp [LTrue,pos,h0] at hl
    · have he : l=pos 1 := by simpa using (List.eq_of_mem_replicate hb)
      subst l;simp [LTrue,pos,h1] at hl
  · rintro ⟨l,hl,hb⟩;exact ⟨l,Or.inl (Or.inl hl),hb⟩

theorem shift_sat (v : Nat→Bool) (c : List Literal) :
    ClauseSat v (shiftClause c) ↔ ClauseSat (fun i=>v (i+2)) c := by
  unfold ClauseSat shiftClause
  constructor
  · rintro ⟨l,hl,h⟩
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hl
    exact ⟨x,hx,h⟩
  · rintro ⟨l,hl,h⟩
    exact ⟨shiftLit l,List.mem_map.mpr ⟨l,hl,rfl⟩,h⟩

theorem false_units_sat (v : Nat→Bool) : CNFSat v falseUnits ↔ v 0=false ∧ v 1=false := by
  simp [CNFSat,falseUnits,clause_neg]

/-- Every deficit of at least six tokens has a unique canonical fill with
three-token false literals of name 0 and four-token ones of name 1.
The bound b<3 avoids any search or count of prior clauses. -/
theorem pad_counts (d : Nat) (hd : 6≤d) :
    ∃ a b : Nat,b<3 ∧ 3*a+4*b=d := by
  let b:=d%3
  have hb : b<3 := Nat.mod_lt _ (by decide)
  have he := Nat.mod_add_div d 3
  have hb' : b≤d/3 := by unfold b at *;omega
  refine ⟨d/3-b,b,hb,?_⟩
  unfold b at *
  omega

theorem pad_counts_unique {d a b a' b' : Nat}
    (h : 3*a+4*b=d) (h' : 3*a'+4*b'=d) (hb : b<3) (hb' : b'<3) :
    a=a' ∧ b=b' := by omega

def fill (d : Nat) : Nat×Nat := (d/3-d%3,d%3)
theorem fill_exact (d : Nat) (hd : 6≤d) : (fill d).2<3 ∧ 3*(fill d).1+4*(fill d).2=d := by
  unfold fill
  have hb:=Nat.mod_lt d (by decide : 0<3)
  have he:=Nat.mod_add_div d 3
  constructor
  · exact hb
  · omega

/-- Actual raw token words, coded by numbers 0..5. -/
def tokenWord : Nat→Word
  | 0=>tokenOpen | 1=>tokenClose | 2=>tokenPos | 3=>tokenNeg
  | 4=>tokenStroke | 5=>tokenEnd | _=>[]

def litTokens (l : Literal) : List Nat :=
  [if l.positive then 2 else 3]++List.replicate (l.zeroBasedName+1) 4++[5]
def clauseTokens (c : List Literal) : List Nat :=
  [0]++(c.map litTokens).flatten++[1]
def cnfTokens (f : CNF) : List Nat := (f.map clauseTokens).flatten
def renderTokens (s : List Nat) : Word := (s.map tokenWord).flatten

theorem render_append (a b : List Nat) : renderTokens (a++b)=renderTokens a++renderTokens b := by simp [renderTokens]
theorem render_flatten (a : List (List Nat)) :
    renderTokens a.flatten=(a.map renderTokens).flatten := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [List.flatten_cons,render_append,ih]

theorem render_lit (l : Literal) : renderTokens (litTokens l)=encodeLiteral l := by
  cases l with
  | mk i b =>
    cases b <;> simp [renderTokens,litTokens,encodeLiteral,tokenWord,List.map_replicate,List.append_assoc]

theorem render_clause (c : List Literal) : renderTokens (clauseTokens c)=encodeClause c := by
  rw [clauseTokens,render_append,render_append,render_flatten]
  simp [renderTokens,tokenWord,encodeClause,List.map_map,Function.comp_def,List.append_assoc]
  have he : (fun x : Literal => (List.map tokenWord (litTokens x)).flatten)=encodeLiteral := funext render_lit
  rw [he]

theorem render_cnf (f : CNF) : renderTokens (cnfTokens f)++[true]=encodeCNF f := by
  rw [cnfTokens,render_flatten]
  simp [encodeCNF,List.map_map,Function.comp_def,render_clause]

theorem lit_tokens_length (l : Literal) : (litTokens l).length=l.zeroBasedName+3 := by simp [litTokens]

theorem clause_pad_length (c : List Literal) (a b : Nat) :
    (clauseTokens (padClause c a b)).length=(clauseTokens c).length+3*a+4*b := by
  unfold clauseTokens padClause
  simp [List.map_replicate,List.flatten_append,List.length_append,List.length_flatten,List.map_map,lit_tokens_length,pos]
  omega

def paddedAt (L : Nat) (c : List Literal) : List Literal :=
  let (a,b):=fill (L-(clauseTokens c).length)
  padClause c a b

theorem paddedAt_length (L : Nat) (c : List Literal) (h : (clauseTokens c).length+6≤L) :
    (clauseTokens (paddedAt L c)).length=L := by
  unfold paddedAt
  rw [clause_pad_length]
  have hf := (fill_exact (L-(clauseTokens c).length) (by omega)).2
  omega

theorem paddedAt_sat (L : Nat) (c : List Literal) (v : Nat→Bool)
    (h0 : v 0=false) (h1 : v 1=false) : ClauseSat v (paddedAt L c) ↔ ClauseSat v c := by
  unfold paddedAt
  exact pad_sat _ _ _ _ h0 h1

def paddedCNF (L : Nat) (f : CNF) : CNF := falseUnits++(shifted f).map (paddedAt L)

theorem paddedCNF_exact (L : Nat) (f : CNF) (v : Nat→Bool) :
    CNFSat v (paddedCNF L f) ↔ v 0=false ∧ v 1=false ∧ CNFSat (fun i=>v (i+2)) f := by
  rw [paddedCNF,cnf_append,false_units_sat]
  constructor
  · rintro ⟨⟨h0,h1⟩,hp⟩
    refine ⟨h0,h1,?_⟩
    intro c hc
    have hm : paddedAt L (shiftClause c)∈(shifted f).map (paddedAt L) :=
      List.mem_map.mpr ⟨shiftClause c,List.mem_map.mpr ⟨c,hc,rfl⟩,rfl⟩
    exact (shift_sat v c).mp ((paddedAt_sat L (shiftClause c) v h0 h1).mp (hp _ hm))
  · rintro ⟨h0,h1,hp⟩
    refine ⟨⟨h0,h1⟩,?_⟩
    intro c hc
    obtain ⟨sc,hsc,rfl⟩:=List.mem_map.mp hc
    obtain ⟨c,hcf,rfl⟩:=List.mem_map.mp hsc
    exact (paddedAt_sat L (shiftClause c) v h0 h1).mpr ((shift_sat v c).mpr (hp c hcf))

theorem padded_sat_exists (L : Nat) (f : CNF) :
    (∃ v,CNFSat v (paddedCNF L f)) ↔ ∃ v,CNFSat v f := by
  constructor
  · rintro ⟨v,h⟩;exact ⟨_,((paddedCNF_exact L f v).mp h).2.2⟩
  · rintro ⟨v,h⟩
    let u : Nat→Bool := fun j=>if j<2 then false else v (j-2)
    have h0 : u 0=false := rfl
    have h1 : u 1=false := rfl
    have he : (fun i=>u (i+2))=v := by funext i;simp [u]
    exact ⟨u,(paddedCNF_exact L f u).mpr ⟨h0,h1,he.symm ▸ h⟩⟩

theorem padded_native_sat (L : Nat) (f : CNF) :
    (∃ w : Word,RawParser.verify (encodeCNF (paddedCNF L f)) (PaperI.Native.mark w)=true) ↔
    ∃ w : Word,RawParser.verify (encodeCNF f) (PaperI.Native.mark w)=true := by
  rw [← native_sat_iff,← native_sat_iff,padded_sat_exists]

/-! Arithmetic-progression clause layout. All genuine gate clauses are
one head literal followed by zero or more same-polarity literals at a fixed
arithmetic progression of names. Binary clauses use a one-element tail. -/

structure Record where
  headName : Nat
  headPositive : Bool
  tailStart : Nat
  tailStep : Nat
  tailCount : Nat
  tailPositive : Bool
  deriving Repr

def Record.clause (r : Record) : List Literal :=
  ⟨r.headName,r.headPositive⟩::(List.range r.tailCount).map
    (fun j=>⟨r.tailStart+j*r.tailStep,r.tailPositive⟩)

def tri : Nat→Nat
  | 0=>0
  | n+1=>tri n+n

def tailPrefix (start step j : Nat) : Nat := j*(start+3)+step*tri j

theorem tri_double (j : Nat) : 2*tri j+j=j*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [tri,Nat.succ_eq_add_one,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

theorem prefix_double (start step j : Nat) :
    2*tailPrefix start step j+step*j=2*(j*(start+3))+step*(j*j) := by
  unfold tailPrefix
  rw [Nat.mul_add]
  have h : 2*(step*tri j)+step*j=step*(2*tri j+j) := by
    rw [Nat.mul_add]
    simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  calc
    _ = 2*(j*(start+3))+(2*(step*tri j)+step*j) := by omega
    _ = _ := by rw [h,tri_double]

theorem prefix_double_exact (start step j u : Nat) :
    2*u+step*j=2*(j*(start+3))+step*(j*j) ↔ u=tailPrefix start step j := by
  rw [← prefix_double start step j]
  omega

theorem tailPrefix_succ (start step j : Nat) :
    tailPrefix start step (j+1)=tailPrefix start step j+(start+j*step+3) := by
  unfold tailPrefix
  simp only [tri,Nat.add_mul,Nat.one_mul,Nat.mul_add]
  rw [Nat.mul_comm step j]
  omega

def tailTokens (start step count : Nat) (pol : Bool) : List Nat :=
  ((List.range count).map fun j=>litTokens ⟨start+j*step,pol⟩).flatten

theorem tailTokens_succ (start step count : Nat) (pol : Bool) :
    tailTokens start step (count+1) pol =
      tailTokens start step count pol++litTokens ⟨start+count*step,pol⟩ := by
  simp [tailTokens,List.range_succ,List.map_append,List.flatten_append]

theorem tailTokens_length (start step count : Nat) (pol : Bool) :
    (tailTokens start step count pol).length=tailPrefix start step count := by
  induction count with
  | zero => simp [tailTokens,tailPrefix,tri]
  | succ j ih =>
    rw [tailTokens_succ,List.length_append,ih,lit_tokens_length,tailPrefix_succ]

theorem record_tokens_layout (r : Record) :
    clauseTokens r.clause = [0]++litTokens ⟨r.headName,r.headPositive⟩++
      tailTokens r.tailStart r.tailStep r.tailCount r.tailPositive++[1] := by
  simp [Record.clause,clauseTokens,tailTokens,List.map_map,Function.comp_def,List.append_assoc]

theorem record_tokens_length (r : Record) :
    (clauseTokens r.clause).length=2+(r.headName+3)+tailPrefix r.tailStart r.tailStep r.tailCount := by
  rw [record_tokens_layout]
  simp [tailTokens_length,lit_tokens_length]
  omega

def TokenAt (xs : List Nat) (j code : Nat) : Prop := j<xs.length ∧ xs.getD j 6=code

theorem token_at_append (xs ys : List Nat) (j code : Nat) :
    TokenAt (xs++ys) j code ↔ TokenAt xs j code ∨
      ∃ t, j=xs.length+t ∧ TokenAt ys t code := by
  unfold TokenAt
  simp only [List.length_append]
  constructor
  · rintro ⟨hj,hb⟩
    by_cases h : j<xs.length
    · exact Or.inl ⟨h,by rw [← PaperI.DynamicProof.append_getD_left _ _ _ h];exact hb⟩
    · have he : j=xs.length+(j-xs.length) := by omega
      refine Or.inr ⟨j-xs.length,he,by omega,?_⟩
      have hb' : (xs++ys).getD (xs.length+(j-xs.length)) 6=code := by rw [← he];exact hb
      rwa [PaperI.DynamicProof.append_getD_right] at hb'
  · rintro (⟨hj,hb⟩|⟨t,rfl,ht,hb⟩)
    · exact ⟨by omega,by rw [PaperI.DynamicProof.append_getD_left _ _ _ hj];exact hb⟩
    · exact ⟨by omega,by rw [PaperI.DynamicProof.append_getD_right];exact hb⟩

theorem token_at_single (a j b : Nat) : TokenAt [a] j b ↔ j=0∧a=b := by
  unfold TokenAt
  constructor
  · rintro ⟨h,h'⟩
    have he : j=0 := by simp at h;omega
    subst j
    exact ⟨rfl,h'⟩
  · rintro ⟨rfl,rfl⟩;simp

def LitAt (name : Nat) (pol : Bool) (j code : Nat) : Prop :=
  (j=0∧code=(if pol then 2 else 3))∨
  (1≤j∧j≤name+1∧code=4)∨(j=name+2∧code=5)

theorem lit_token_at (name : Nat) (pol : Bool) (j code : Nat) :
    TokenAt (litTokens ⟨name,pol⟩) j code ↔ LitAt name pol j code := by
  unfold litTokens LitAt
  rw [token_at_append,token_at_append]
  simp only [token_at_single,List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  have hr : ∀ j,TokenAt (List.replicate (name+1) 4) j code ↔ j<name+1∧code=4 := by
    intro j
    unfold TokenAt
    simp only [List.length_replicate]
    constructor
    · rintro ⟨h,he⟩
      have hh : (List.replicate (name+1) 4).getD j 6=4 := by
        simp [List.getD_eq_getElem?_getD,List.getElem?_replicate,h]
      rw [hh] at he
      exact ⟨h,he.symm⟩
    · rintro ⟨h,rfl⟩
      exact ⟨h,by simp [List.getD_eq_getElem?_getD,List.getElem?_replicate,h]⟩
  simp only [hr]
  constructor
  · rintro ((⟨hj,hc⟩|⟨t,he,ht,hc⟩)|⟨t,he,ht,hc⟩)
    · exact Or.inl ⟨hj,hc.symm⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,hc⟩)
    · exact Or.inr (Or.inr ⟨by omega,hc.symm⟩)
  · rintro (⟨hj,hc⟩|⟨hj,hh,hc⟩|⟨hj,hc⟩)
    · exact Or.inl (Or.inl ⟨hj,hc.symm⟩)
    · exact Or.inl (Or.inr ⟨j-1,by omega,by omega,hc⟩)
    · exact Or.inr ⟨0,by omega,rfl,hc.symm⟩

theorem tail_token_at (start step count : Nat) (pol : Bool) (j code : Nat) :
    TokenAt (tailTokens start step count pol) j code ↔
      ∃ i<count,∃ off, j=tailPrefix start step i+off ∧ LitAt (start+i*step) pol off code := by
  induction count with
  | zero => simp [tailTokens,TokenAt]
  | succ n ih =>
    rw [tailTokens_succ,token_at_append,ih,tailTokens_length]
    constructor
    · rintro (⟨i,hi,off,hj,hp⟩|⟨off,hj,hp⟩)
      · exact ⟨i,by omega,off,hj,hp⟩
      · exact ⟨n,by omega,off,hj,(lit_token_at _ _ _ _).mp hp⟩
    · rintro ⟨i,hi,off,hj,hp⟩
      by_cases he : i=n
      · subst i;exact Or.inr ⟨off,hj,(lit_token_at _ _ _ _).mpr hp⟩
      · exact Or.inl ⟨i,by omega,off,hj,hp⟩

theorem tail_uniform (name count : Nat) (pol : Bool) :
    tailTokens name 0 count pol = ((List.replicate count (⟨name,pol⟩ : Literal)).map litTokens).flatten := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [tailTokens_succ,ih]
    simp [List.replicate_succ',List.map_append,List.flatten_append]

def bodyEnd (r : Record) := 1+(r.headName+3)+tailPrefix r.tailStart r.tailStep r.tailCount

def recordData (r : Record) (a b : Nat) : List Nat :=
  [0]++litTokens ⟨r.headName,r.headPositive⟩++
  tailTokens r.tailStart r.tailStep r.tailCount r.tailPositive++
  tailTokens 0 0 a true++tailTokens 1 0 b true++[1]

theorem record_data_actual (r : Record) (a b : Nat) :
    recordData r a b=clauseTokens (padClause r.clause a b) := by
  rw [recordData,tail_uniform,tail_uniform]
  simp [padClause,clauseTokens,Record.clause,tailTokens,List.map_append,List.flatten_append,List.map_map,Function.comp_def,List.append_assoc,pos]

theorem record_data_length (r : Record) (a b : Nat) :
    (recordData r a b).length=bodyEnd r+3*a+4*b+1 := by
  rw [record_data_actual,clause_pad_length,record_tokens_length]
  unfold bodyEnd;omega

def ShiftAt (base : Nat) (x : List Nat) (j code : Nat) :=
  ∃ off,j=base+off∧TokenAt x off code

theorem token_append_shift (base : Nat) (a b : List Nat) (j code : Nat) :
    ShiftAt base (a++b) j code ↔ ShiftAt base a j code ∨ ShiftAt (base+a.length) b j code := by
  unfold ShiftAt
  constructor
  · rintro ⟨off,he,h⟩
    rcases (token_at_append a b off code).mp h with ha|⟨t,ht,hb⟩
    · exact Or.inl ⟨off,he,ha⟩
    · exact Or.inr ⟨t,by omega,hb⟩
  · rintro (⟨off,he,ha⟩|⟨off,he,hb⟩)
    · exact ⟨off,he,(token_at_append a b off code).mpr (Or.inl ha)⟩
    · exact ⟨a.length+off,by omega,(token_at_append a b _ _).mpr (Or.inr ⟨_,rfl,hb⟩)⟩

theorem token_shift_zero (xs : List Nat) (j code : Nat) :
    ShiftAt 0 xs j code ↔ TokenAt xs j code := by simp [ShiftAt]

theorem shifted_single (base a j code : Nat) : ShiftAt base [a] j code ↔ j=base∧code=a := by
  unfold ShiftAt
  simp only [token_at_single]
  constructor
  · rintro ⟨off,he,rfl,h⟩
    exact ⟨by omega,h.symm⟩
  · rintro ⟨he,h⟩
    exact ⟨0,by omega,rfl,h.symm⟩

def SegAt (base start step count : Nat) (pol : Bool) (j code : Nat) : Prop :=
  ∃ i<count,∃ off,j=base+tailPrefix start step i+off ∧ LitAt (start+i*step) pol off code

theorem seg_at_exact (base start step count : Nat) (pol : Bool) (j code : Nat) :
    ShiftAt base (tailTokens start step count pol) j code ↔ SegAt base start step count pol j code := by
  unfold ShiftAt SegAt
  constructor
  · rintro ⟨off,he,hp⟩
    obtain ⟨i,hi,u,hu,hp⟩ := (tail_token_at _ _ _ _ _ _).mp hp
    exact ⟨i,hi,u,by omega,hp⟩
  · rintro ⟨i,hi,off,he,hp⟩
    exact ⟨tailPrefix start step i+off,by omega,(tail_token_at _ _ _ _ _ _).mpr ⟨i,hi,off,rfl,hp⟩⟩

def RecordAt (r : Record) (L a b j code : Nat) : Prop :=
  L=bodyEnd r+3*a+4*b+1 ∧
  ((j=0∧code=0)∨
    (∃ off,j=1+off∧LitAt r.headName r.headPositive off code)∨
    SegAt (1+(r.headName+3)) r.tailStart r.tailStep r.tailCount r.tailPositive j code∨
    SegAt (bodyEnd r) 0 0 a true j code∨
    SegAt (bodyEnd r+3*a) 1 0 b true j code∨
    (j+1=L∧code=1))

theorem record_address_exact (r : Record) (L a b j code : Nat)
    (hL : L=bodyEnd r+3*a+4*b+1) :
    RecordAt r L a b j code ↔ TokenAt (recordData r a b) j code := by
  rw [← token_shift_zero (recordData r a b)]
  unfold RecordAt recordData
  simp only [hL,true_and,token_append_shift,shifted_single,seg_at_exact,
     List.length_append,List.length_cons,List.length_nil,Nat.zero_add,lit_tokens_length,tailTokens_length]
  have h0 : tailPrefix 0 0 a=3*a := by simp [tailPrefix,Nat.mul_comm]
  have h1 : tailPrefix 1 0 b=4*b := by simp [tailPrefix,Nat.mul_comm]
  rw [h0,h1]
  simp only [bodyEnd,ShiftAt,lit_token_at]
  constructor
  · intro h
    rcases h with h|h|h|h|h|h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨by omega,h.2⟩
  · intro h
    rcases h with ((((h|h)|h)|h)|h)|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,h.2⟩))))

open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula

def N := numeral
def plus := add
def times := mul
def conj := NativeFormula.and
def disj := NativeFormula.or

/-- Pure old-language equality for twice the prefix length, avoiding a
division term and avoiding any sum of variable many numbers. -/
def prefixRel (start step j u : E) : P :=
  eq (plus (times (N 2) u) (times step j))
    (plus (times (N 2) (times j (plus start (N 3)))) (times step (times j j)))

def litAtRel (name pol j code : E) : P :=
  disj (conj (eq j zero)
      (disj (conj (eq pol one) (eq code (N 2))) (conj (eq pol zero) (eq code (N 3)))))
    (disj (conj (le one j) (conj (le j (succ name)) (eq code (N 4))))
      (conj (eq j (plus name (N 2))) (eq code (N 5))))

def segAtRel (L base start step count pol j code : E) : P :=
  existsN count fun i=>conj (lt i count) (existsN L fun u=>
    conj (prefixRel start step i u) (existsN L fun off=>
      conj (eq j (plus (plus base u) off)) (litAtRel (plus start (times i step)) pol off code)))

def recordAtRel (j code L headName headPol start step count tailPol a b : E) : P :=
  existsN L fun u=>
    let hb := plus one (plus headName (N 3))
    let bodyEnd := plus hb u
    conj (prefixRel start step count u)
      (conj (eq L (plus (plus (plus bodyEnd (times (N 3) a)) (times (N 4) b)) one))
        (disj (conj (eq j zero) (eq code zero))
        (disj (existsN L fun off=>conj (eq j (plus one off)) (litAtRel headName headPol off code))
        (disj (segAtRel L hb start step count tailPol j code)
        (disj (segAtRel L bodyEnd zero zero a one j code)
        (disj (segAtRel L (plus bodyEnd (times (N 3) a)) one zero b one j code)
          (conj (eq (succ j) L) (eq code one))))))))

def recordTokenFormula : Formula :=
  recordAtRel (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) (free 6) (free 7) (free 8) (free 9) (free 10) 0

def recordEnv (r : Record) (L a b j code : Nat) : NEnv listModel :=
  fun x=>if x=0 then j else if x=1 then code else if x=2 then L else
    if x=3 then r.headName else if x=4 then if r.headPositive then (1:Nat) else (0:Nat) else
    if x=5 then r.tailStart else if x=6 then r.tailStep else if x=7 then r.tailCount else
    if x=8 then if r.tailPositive then (1:Nat) else (0:Nat) else if x=9 then a else b

def SegBound (L base start step count : Nat) (pol : Bool) (j code : Nat) : Prop :=
  ∃ i<count, ∃ u≤L,2*u+step*i=2*(i*(start+3))+step*(i*i) ∧
    ∃ off≤L,j=base+u+off∧LitAt (start+i*step) pol off code

theorem seg_bound_exact (L base start step count : Nat) (pol : Bool) (j code : Nat) (hj : j≤L) :
    SegBound L base start step count pol j code ↔ SegAt base start step count pol j code := by
  constructor
  · rintro ⟨i,hi,u,hu,hpre,off,hof,hj,hp⟩
    have he := (prefix_double_exact start step i u).mp hpre
    subst u
    exact ⟨i,hi,off,hj,hp⟩
  · rintro ⟨i,hi,off,hj',hp⟩
    refine ⟨i,hi,tailPrefix start step i,by omega,prefix_double _ _ _,off,by omega,hj',hp⟩

def RecordBound (r : Record) (L a b j code : Nat) : Prop :=
  ∃ u≤L,2*u+r.tailStep*r.tailCount=2*(r.tailCount*(r.tailStart+3))+r.tailStep*(r.tailCount*r.tailCount) ∧
    L=(1+(r.headName+3)+u)+3*a+4*b+1 ∧
    ((j=0∧code=0)∨
      (∃ off≤L,j=1+off∧LitAt r.headName r.headPositive off code)∨
      SegBound L (1+(r.headName+3)) r.tailStart r.tailStep r.tailCount r.tailPositive j code∨
      SegBound L (1+(r.headName+3)+u) 0 0 a true j code∨
      SegBound L (1+(r.headName+3)+u+3*a) 1 0 b true j code∨
      (j+1=L∧code=1))

theorem record_bound_exact (r : Record) (L a b j code : Nat) (hj : j≤L) :
    RecordBound r L a b j code ↔ RecordAt r L a b j code := by
  unfold RecordBound RecordAt
  constructor
  · rintro ⟨u,hu,he,hL,h⟩
    have he' := (prefix_double_exact r.tailStart r.tailStep r.tailCount u).mp he
    subst u
    refine ⟨hL,?_⟩
    rcases h with h|⟨off,hof,hh,hp⟩|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨off,hh,hp⟩)
    · exact Or.inr (Or.inr (Or.inl ((seg_bound_exact _ _ _ _ _ _ _ _ hj).mp h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((seg_bound_exact _ _ _ _ _ _ _ _ hj).mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((seg_bound_exact _ _ _ _ _ _ _ _ hj).mp h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · rintro ⟨hL,h⟩
    have hu : tailPrefix r.tailStart r.tailStep r.tailCount≤L := by unfold bodyEnd at hL;omega
    refine ⟨_,hu,prefix_double _ _ _,hL,?_⟩
    rcases h with h|⟨off,hh,hp⟩|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨off,by omega,hh,hp⟩)
    · exact Or.inr (Or.inr (Or.inl ((seg_bound_exact _ _ _ _ _ _ _ _ hj).mpr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((seg_bound_exact _ _ _ _ _ _ _ _ hj).mpr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((seg_bound_exact _ _ _ _ _ _ _ _ hj).mpr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem record_formula_bound (r : Record) (L a b j code : Nat) (s : SEnv listModel) :
    Eval listModel (recordEnv r L a b j code) s recordTokenFormula ↔ RecordBound r L a b j code := by
  cases r with
  | mk hn hp start step count tp =>
    cases hp <;> cases tp <;>
      simp [recordTokenFormula,recordAtRel,segAtRel,prefixRel,litAtRel,RecordBound,SegBound,LitAt,
        recordEnv,N,plus,times,conj,disj,free,zero,one,succ,numeral,eq,le,lt,existsN,
        NativeFormula.and,NativeFormula.or,add,mul,Eval,evalTerm,listModel,push,eval_natTerm_expanded,
        Nat.lt_iff_le_and_ne,and_imp,Nat.add_assoc,← and_assoc]

theorem record_formula_exact (r : Record) (L a b j code : Nat) (s : SEnv listModel)
    (hj : j≤L) (hL : L=bodyEnd r+3*a+4*b+1) :
    Eval listModel (recordEnv r L a b j code) s recordTokenFormula ↔ TokenAt (recordData r a b) j code :=
  (record_formula_bound r L a b j code s).trans
    ((record_bound_exact r L a b j code hj).trans (record_address_exact r L a b j code hL))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem record_formula_scoped : formulaScoped 11 0 recordTokenFormula := by
  simp [recordTokenFormula,recordAtRel,segAtRel,prefixRel,litAtRel,N,plus,times,conj,disj,
    free,zero,one,succ,numeral,eq,le,lt,existsN,NativeFormula.and,NativeFormula.or,add,mul,
    formulaScoped,termScoped,natTerm_scoped]

/-! Complete fixed-layout descriptor table and marked raw emitter. A
represented table uses fixed-width one-hot numeric fields, not counted
variable-length prefixes. -/

structure Descriptor where
  record : Record
  pad3 : Nat
  pad4 : Nat

def Descriptor.field (d : Descriptor) : Nat→Nat
  | 0=>d.record.headName
  | 1=>if d.record.headPositive then 1 else 0
  | 2=>d.record.tailStart
  | 3=>d.record.tailStep
  | 4=>d.record.tailCount
  | 5=>if d.record.tailPositive then 1 else 0
  | 6=>d.pad3
  | _=>d.pad4

def dummyDesc : Descriptor := ⟨⟨0,false,0,0,0,true⟩,0,0⟩

def descriptorBound (D : Nat) (d : Descriptor) : Prop := ∀ f<8,d.field f≤D
def descriptorGood (D L : Nat) (d : Descriptor) : Prop :=
  descriptorBound D d ∧ L=bodyEnd d.record+3*d.pad3+4*d.pad4+1

open PaperI.Native PaperI.DynamicProof PaperI.TransitionProof

def descriptorWire (D : Nat) (d : Descriptor) : List Word :=
  (List.range 8).map fun f=>oneHot (D+1) (d.field f)
def descCodec (D : Nat) := listCodec (bitsCodec (D+1)) 8
def tableWire (D : Nat) (ds : List Descriptor) : Word :=
  mark ((listCodec (descCodec D) ds.length).encode (ds.map (descriptorWire D)))

theorem descriptor_wire_good (D : Nat) (d : Descriptor) :
    (descCodec D).good (descriptorWire D d) := by
  unfold descCodec descriptorWire
  apply (listCodec_good _ _ _).mpr
  refine ⟨by simp,?_⟩
  intro row hr
  obtain ⟨f,_,rfl⟩:=List.mem_map.mp hr
  exact oneHot_length _ _

theorem table_wire_good (D : Nat) (ds : List Descriptor) :
    (listCodec (descCodec D) ds.length).good (ds.map (descriptorWire D)) := by
  apply (listCodec_good _ _ _).mpr
  refine ⟨by simp,?_⟩
  intro row hr
  obtain ⟨d,_,rfl⟩:=List.mem_map.mp hr
  exact descriptor_wire_good D d

theorem table_field_bit (D : Nat) (ds : List Descriptor) {r f v : Nat}
    (hr : r<ds.length) (hf : f<8) (hv : v≤D) :
    bitAt (tableWire D ds) ((r*8+f)*(D+1)+v) ↔ v=(ds.getD r dummyDesc).field f := by
  let A:=descCodec D
  let X:=ds.map (descriptorWire D)
  have hA : A.size=8*(D+1) := by simp [A,descCodec,listCodec_size,bitsCodec]
  have hX := table_wire_good D ds
  have hlen := (listCodec A ds.length).encode_size _ hX
  have hj : f*(D+1)+v<A.size := by
    rw [hA]
    calc
      f*(D+1)+v < f*(D+1)+(D+1):=Nat.add_lt_add_left (by omega) _
      _=(f+1)*(D+1):=by rw [Nat.add_mul,Nat.one_mul]
      _≤8*(D+1):=Nat.mul_le_mul_right _ (by omega)
  have haddr : (r*8+f)*(D+1)+v=r*A.size+(f*(D+1)+v) := by
    rw [hA,Nat.add_mul,Nat.mul_assoc];omega
  have hraw : r*A.size+(f*(D+1)+v)<((listCodec A ds.length).encode X).length := by
    rw [hlen,listCodec_size]
    calc
      _<r*A.size+A.size:=Nat.add_lt_add_left hj _
      _=(r+1)*A.size:=by rw [Nat.add_mul,Nat.one_mul]
      _≤ds.length*A.size:=Nat.mul_le_mul_right _ (by omega)
  unfold bitAt tableWire
  rw [haddr,mark_getD_data hraw,listCodec_getD A ds.length X hX [] hr hj]
  change (A.encode ((ds.map (descriptorWire D)).getD r [])).getD (f*(D+1)+v) false=true ↔ _
  rw [getD_map_in _ _ dummyDesc [] hr]
  change ((descCodec D).encode (descriptorWire D (ds.getD r dummyDesc))).getD (f*(D+1)+v) false=true ↔ _
  have hh := descriptor_wire_good D (ds.getD r dummyDesc)
  change ((listCodec (bitsCodec (D+1)) 8).encode (descriptorWire D (ds.getD r dummyDesc))).getD (f*(D+1)+v) false=true ↔ _
  have hfbit := listCodec_getD (bitsCodec (D+1)) 8 _ hh [] hf (show v<D+1 by omega)
  change ((listCodec (bitsCodec (D+1)) 8).encode (descriptorWire D (ds.getD r dummyDesc))).getD (f*(D+1)+v) false=
    ((descriptorWire D (ds.getD r dummyDesc)).getD f []).getD v false at hfbit
  rw [hfbit]
  change ((descriptorWire D (ds.getD r dummyDesc)).getD f []).getD v false=true ↔ _
  unfold descriptorWire
  have he : ((List.range 8).map (fun f=>oneHot (D+1) ((ds.getD r dummyDesc).field f))).getD f []=
      oneHot (D+1) ((ds.getD r dummyDesc).field f) := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hf]
  rw [he,oneHot_get (by omega)]
  simp

def fieldAddr (D row f v : E) := plus (times (plus (times row (N 8)) f) (succ D)) v
def withField (D row f : E) (p : E→P) : P :=
  existsN D fun v=>conj (bit (fieldAddr D row f v) 0) (p v)

def rowTokenRel (D row L j code : E) : P :=
  withField D row zero fun hn=>
  withField D row one fun hp=>
  withField D row (N 2) fun start=>
  withField D row (N 3) fun step=>
  withField D row (N 4) fun count=>
  withField D row (N 5) fun tp=>
  withField D row (N 6) fun a=>
  withField D row (N 7) fun b=>
    recordAtRel j code L hn hp start step count tp a b

def rawRowFormula : Formula := rowTokenRel (free 0) (free 1) (free 2) (free 3) (free 4) 0
def rowNumEnv (D row L j code : Nat) : NEnv listModel :=
  fun x=>if x=0 then D else if x=1 then row else if x=2 then L else if x=3 then j else code

def RowLocal (D row L j code : Nat) (W : Word) : Prop :=
  ∃ hn≤D,bitAt W ((row*8+0)*(D+1)+hn) ∧
  ∃ hp≤D,bitAt W ((row*8+1)*(D+1)+hp) ∧
  ∃ start≤D,bitAt W ((row*8+2)*(D+1)+start) ∧
  ∃ step≤D,bitAt W ((row*8+3)*(D+1)+step) ∧
  ∃ count≤D,bitAt W ((row*8+4)*(D+1)+count) ∧
  ∃ tp≤D,bitAt W ((row*8+5)*(D+1)+tp) ∧
  ∃ a≤D,bitAt W ((row*8+6)*(D+1)+a) ∧
  ∃ b≤D,bitAt W ((row*8+7)*(D+1)+b) ∧
    (hp=0∨hp=1) ∧ (tp=0∨tp=1) ∧
    RecordBound ⟨hn,hp==1,start,step,count,tp==1⟩ L a b j code

/- Numeric table interpretation without any global prefix count. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem row_formula_exact_table (D L j code : Nat) (ds : List Descriptor) {row : Nat} (hr : row<ds.length)
    (hd : descriptorGood D L (ds.getD row dummyDesc)) (hj : j≤L) :
    Eval listModel (rowNumEnv D row L j code) (fun _=>tableWire D ds) rawRowFormula ↔
      TokenAt (recordData (ds.getD row dummyDesc).record (ds.getD row dummyDesc).pad3 (ds.getD row dummyDesc).pad4) j code := by
  let d:=ds.getD row dummyDesc
  have hf : ∀ f<8,∀ v≤D,bitAt (tableWire D ds) ((row*8+f)*(D+1)+v) ↔ v=d.field f :=
    fun f hfv v hv=>table_field_bit D ds hr hfv hv
  have hb : ∀ f<8,d.field f≤D := hd.1
  -- Normalize the literal nested binders to a table-field query followed by
  -- the already verified record predicate.
  have hnorm :
      Eval listModel (rowNumEnv D row L j code) (fun _=>tableWire D ds) rawRowFormula ↔
      ∃ hn≤D,bitAt (tableWire D ds) ((row*8+0)*(D+1)+hn) ∧
      ∃ hp≤D,bitAt (tableWire D ds) ((row*8+1)*(D+1)+hp) ∧
      ∃ start≤D,bitAt (tableWire D ds) ((row*8+2)*(D+1)+start) ∧
      ∃ step≤D,bitAt (tableWire D ds) ((row*8+3)*(D+1)+step) ∧
      ∃ count≤D,bitAt (tableWire D ds) ((row*8+4)*(D+1)+count) ∧
      ∃ tp≤D,bitAt (tableWire D ds) ((row*8+5)*(D+1)+tp) ∧
      ∃ a≤D,bitAt (tableWire D ds) ((row*8+6)*(D+1)+a) ∧
      ∃ b≤D,bitAt (tableWire D ds) ((row*8+7)*(D+1)+b) ∧
        Eval listModel (fun x:Nat=>if x=0 then j else if x=1 then code else if x=2 then L else
          if x=3 then hn else if x=4 then hp else if x=5 then start else if x=6 then step else if x=7 then count else
          if x=8 then tp else if x=9 then a else b) (fun _=>tableWire D ds) recordTokenFormula := by
    simp [rawRowFormula,rowTokenRel,withField,fieldAddr,recordTokenFormula,recordAtRel,segAtRel,prefixRel,litAtRel,
      rowNumEnv,N,plus,times,conj,disj,free,zero,one,succ,numeral,eq,le,lt,existsN,bit,bitAt,
      NativeFormula.and,NativeFormula.or,add,mul,Eval,evalTerm,listModel,push,eval_natTerm_expanded,
      Nat.lt_iff_le_and_ne,and_imp,Nat.add_assoc]
  rw [hnorm]
  have hrecord := record_formula_exact d.record L d.pad3 d.pad4 j code (fun _=>tableWire D ds) hj hd.2
  constructor
  · rintro ⟨hn,hhn,hbn,hp,hhp,hbp,start,hs,hbs,step,hst,hbst,count,hc,hbc,tp,ht,hbt,a,ha,hba,b,hb',hbb,h⟩
    have hn' := (hf 0 (by decide) hn hhn).mp hbn
    have hp' := (hf 1 (by decide) hp hhp).mp hbp
    have hs' := (hf 2 (by decide) start hs).mp hbs
    have hst' := (hf 3 (by decide) step hst).mp hbst
    have hc' := (hf 4 (by decide) count hc).mp hbc
    have ht' := (hf 5 (by decide) tp ht).mp hbt
    have ha' := (hf 6 (by decide) a ha).mp hba
    have hb'' := (hf 7 (by decide) b hb').mp hbb
    subst hn;subst hp;subst start;subst step;subst count;subst tp;subst a;subst b
    exact hrecord.mp h
  · intro h
    exact ⟨_,hb 0 (by decide),(hf 0 (by decide) _ (hb 0 (by decide))).mpr rfl,
      _,hb 1 (by decide),(hf 1 (by decide) _ (hb 1 (by decide))).mpr rfl,
      _,hb 2 (by decide),(hf 2 (by decide) _ (hb 2 (by decide))).mpr rfl,
      _,hb 3 (by decide),(hf 3 (by decide) _ (hb 3 (by decide))).mpr rfl,
      _,hb 4 (by decide),(hf 4 (by decide) _ (hb 4 (by decide))).mpr rfl,
      _,hb 5 (by decide),(hf 5 (by decide) _ (hb 5 (by decide))).mpr rfl,
      _,hb 6 (by decide),(hf 6 (by decide) _ (hb 6 (by decide))).mpr rfl,
      _,hb 7 (by decide),(hf 7 (by decide) _ (hb 7 (by decide))).mpr rfl,hrecord.mpr h⟩

/-! Complete raw CNF word emitted with one bounded formula. Eleven
fixed tokens are the two unpadded false-variable units. Each following
record has exactly L tokens, and the final marker is at a fixed address. -/

def unitTokens : List Nat := [0,3,4,5,1,0,3,4,4,5,1]

def fixedOr : List P→P
  | []=>fun _=>.falsum
  | p::ps=>disj p (fixedOr ps)

def unitTokenRel (t code : E) : P :=
  fixedOr ((List.range 11).map fun i=>conj (eq t (N i)) (eq code (N (unitTokens.getD i 6))))

def tokenBitRel (code off : E) : P :=
  disj (conj (eq off zero) (disj (eq code (N 4)) (eq code (N 5))))
    (disj (conj (eq off one) (disj (eq code (N 2)) (eq code (N 3))))
      (conj (eq off (N 2)) (disj (eq code one) (disj (eq code (N 3)) (eq code (N 5))))))

def tokenCount (rows L : E) := plus (N 11) (times rows L)
def markerAddr (rows L : E) := times (N 3) (tokenCount rows L)

def fullTokenRel (D rows L t code : E) : P :=
  disj (unitTokenRel t code)
    (existsN rows fun r=>conj (lt r rows) (existsN L fun k=>
      conj (lt k L) (conj (eq t (plus (plus (N 11) (times r L)) k)) (rowTokenRel D r L k code))))

def emitBitRel (j rows L D : E) : P :=
  disj (eq j (markerAddr rows L))
    (existsN (tokenCount rows L) fun t=>conj (lt t (tokenCount rows L))
      (existsN (N 2) fun off=>conj (eq j (plus (times (N 3) t) off))
        (existsN (N 5) fun code=>conj (tokenBitRel code off) (fullTokenRel D rows L t code))))

def emitFormula : Formula := emitBitRel (free 0) (free 1) (free 2) (free 3) 0
def emitMarker : NTerm := markerAddr (free 0) (free 1) 0
def emitBound : NTerm := succ (markerAddr (free 0) (free 1)) 0

def emitEnv (rows L D j : Nat) : NEnv listModel :=
  fun x=>if x=0 then j else if x=1 then rows else if x=2 then L else D

def TokenBit (code off : Nat) : Prop :=
  (off=0∧(code=4∨code=5))∨(off=1∧(code=2∨code=3))∨(off=2∧(code=1∨code=3∨code=5))

theorem token_bit_exact (code off : Nat) (hc : code≤5) (ho : off≤2) :
    TokenBit code off ↔ bitAt (tokenWord code) off := by
  have hcs : code=0∨code=1∨code=2∨code=3∨code=4∨code=5 := by omega
  have hos : off=0∨off=1∨off=2 := by omega
  rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hos with rfl|rfl|rfl <;>
    simp [TokenBit,bitAt,tokenWord,tokenOpen,tokenClose,tokenPos,tokenNeg,tokenStroke,tokenEnd]

theorem unit_tokens_actual : unitTokens=cnfTokens falseUnits := rfl

theorem unit_token_cases (t code : Nat) : TokenAt unitTokens t code ↔
    (t=0∧code=0)∨(t=1∧code=3)∨(t=2∧code=4)∨(t=3∧code=5)∨(t=4∧code=1)∨
    (t=5∧code=0)∨(t=6∧code=3)∨(t=7∧code=4)∨(t=8∧code=4)∨(t=9∧code=5)∨(t=10∧code=1) := by
  by_cases ht : t≤10
  · have hts : t=0∨t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨t=7∨t=8∨t=9∨t=10 := by omega
    rcases hts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [TokenAt,unitTokens,eq_comm]
  · simp [TokenAt,unitTokens]
    omega

theorem unit_token_cases_explicit (t code : Nat) : TokenAt [0,3,4,5,1,0,3,4,4,5,1] t code ↔
    (t=0∧code=0)∨(t=1∧code=3)∨(t=2∧code=4)∨(t=3∧code=5)∨(t=4∧code=1)∨
    (t=5∧code=0)∨(t=6∧code=3)∨(t=7∧code=4)∨(t=8∧code=4)∨(t=9∧code=5)∨(t=10∧code=1) :=
  unit_token_cases t code

def EmitLocal (D rows L j : Nat) (W : Word) : Prop :=
  j=3*(11+rows*L) ∨
    ∃ t<11+rows*L,∃ off≤2,j=3*t+off∧
      ∃ code≤5,TokenBit code off ∧ (TokenAt unitTokens t code ∨
        ∃ r<rows,∃ k<L,t=11+r*L+k ∧
          Eval listModel (rowNumEnv D r L k code) (fun _=>W) rawRowFormula)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
theorem emit_formula_local (D rows L j : Nat) (W : Word) :
    Eval listModel (emitEnv rows L D j) (fun _=>W) emitFormula ↔ EmitLocal D rows L j W := by
  simp [EmitLocal,emitFormula,emitBitRel,fullTokenRel,unitTokenRel,tokenBitRel,fixedOr,unitTokens,
    List.range,List.range.loop,tokenCount,markerAddr,emitEnv,rawRowFormula,rowNumEnv,rowTokenRel,withField,fieldAddr,
    recordAtRel,segAtRel,prefixRel,litAtRel,N,plus,times,conj,disj,free,zero,one,succ,numeral,eq,le,lt,
    existsN,bit,NativeFormula.and,NativeFormula.or,Eval,evalTerm,listModel,push,eval_natTerm_expanded,
    add,mul,bitAt,TokenBit,unit_token_cases_explicit,Nat.lt_iff_le_and_ne,and_imp,Nat.add_assoc,← and_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
theorem emit_formula_scoped : formulaScoped 4 1 emitFormula := by
  simp [emitFormula,emitBitRel,fullTokenRel,unitTokenRel,tokenBitRel,fixedOr,unitTokens,List.range,List.range.loop,
    tokenCount,markerAddr,rowTokenRel,withField,fieldAddr,recordAtRel,segAtRel,prefixRel,litAtRel,
    N,plus,times,conj,disj,free,zero,one,succ,numeral,eq,le,lt,existsN,bit,NativeFormula.and,NativeFormula.or,
    add,mul,formulaScoped,termScoped,natTerm_scoped]

/-- Genuine V0 comprehension of the actual full marked native raw layout.
No assumption of arbitrary counting, circuit evaluation, or externally
supplied output is made. A descriptor table (string 0) is an input.
The marker forces exact physical length, not just a padded upper bound. -/
theorem emit_v0_exists (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) :
    ∃ z : M.Str, M.length z=evalTerm M n s emitBound ∧
      ∀ j, M.le j (evalTerm M n s emitBound) ∧ j≠evalTerm M n s emitBound →
        (M.bit j z ↔ Eval M (push j n) s emitFormula) := by
  let F:=ATGPaperIIIV0Arith.basic_facts M H s
  let m:=evalTerm M n s emitMarker
  have he : evalTerm M n s emitBound = ATGPaperIIIV0Arith.suc M m := rfl
  obtain ⟨z,hlen,hbit⟩ := (V0.comp_semantics M emitFormula emitBound n s).mp
    (H _ (V0.Axiom.compOf emitBound emitFormula) n s)
  have hm : Eval M (push m n) s emitFormula := by
    change Eval M (push m n) s (emitBitRel (free 0) (free 1) (free 2) (free 3) 0)
    unfold emitBitRel disj
    apply Or.inl
    rfl
  have hmle : M.le m (evalTerm M n s emitBound) ∧ m≠evalTerm M n s emitBound := by
    rw [he]
    exact (F.B11 m m).mp (ATGPaperIIIV0Arith.le_refl F m)
  have hmb := (hbit m hmle).mpr hm
  have hstrict := F.L1 m z hmb
  have hlow := ATGPaperIIIV0Arith.suc_le_of_strict F m (M.length z) hstrict
  exact ⟨z,F.B7 _ _ hlen (he.symm ▸ hlow),hbit⟩

def descriptorTokens (d : Descriptor) := recordData d.record d.pad3 d.pad4
def descriptorCNF (ds : List Descriptor) : CNF :=
  falseUnits++ds.map (fun d=>padClause d.record.clause d.pad3 d.pad4)
def tableTokens (ds : List Descriptor) := unitTokens++(ds.map descriptorTokens).flatten

theorem descriptorTokens_length {D L : Nat} {d : Descriptor} (hd : descriptorGood D L d) :
    (descriptorTokens d).length=L := (record_data_length d.record d.pad3 d.pad4).trans hd.2.symm

theorem tableTokens_actual (ds : List Descriptor) : tableTokens ds=cnfTokens (descriptorCNF ds) := by
  unfold tableTokens descriptorCNF cnfTokens
  rw [List.map_append,List.flatten_append]
  change unitTokens++(ds.map descriptorTokens).flatten=cnfTokens falseUnits++_
  rw [← unit_tokens_actual]
  have he : descriptorTokens=(fun d=>clauseTokens (padClause d.record.clause d.pad3 d.pad4)) :=
    funext (fun d=>record_data_actual d.record d.pad3 d.pad4)
  rw [he,List.map_map]
  rfl

theorem flatten_fixed_length {α : Type} (xs : List (List α)) (L : Nat)
    (h : ∀ x∈xs,x.length=L) : xs.flatten.length=xs.length*L := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [h a (by simp),ih (fun x hx=>h x (by simp [hx]))]
    omega

theorem tableTokens_length {D L : Nat} {ds : List Descriptor} (hd : ∀ d∈ds,descriptorGood D L d) :
    (tableTokens ds).length=11+ds.length*L := by
  have hl : ∀ x∈ds.map descriptorTokens,x.length=L := by
    intro x hx
    obtain ⟨d,hdr,rfl⟩:=List.mem_map.mp hx
    exact descriptorTokens_length (hd d hdr)
  simp [tableTokens,unitTokens,flatten_fixed_length _ _ hl];omega

theorem flatten_token_at (xs : List (List Nat)) (L : Nat) (h : ∀ x∈xs,x.length=L) (j code : Nat) :
    TokenAt xs.flatten j code ↔
      ∃ r<xs.length,∃ k<L,j=r*L+k∧TokenAt (xs.getD r []) k code := by
  induction xs generalizing j with
  | nil => simp [TokenAt]
  | cons a as ih =>
    have ha := h a (by simp)
    have hs : ∀ x∈as,x.length=L := fun x hx=>h x (by simp [hx])
    rw [List.flatten_cons,token_at_append]
    constructor
    · rintro (hh|⟨t,ht,hh⟩)
      · exact ⟨0,by simp,j,by simpa [ha] using hh.1,by simp,by simpa using hh⟩
      · obtain ⟨r,hr,k,hk,hj,hp⟩:=(ih hs t).mp hh
        refine ⟨r+1,by simp;omega,k,hk,?_,?_⟩
        · rw [Nat.succ_mul];omega
        · simpa only [List.getD_cons_succ] using hp
    · rintro ⟨r,hr,k,hk,hj,hp⟩
      cases r with
      | zero =>
        have he : j=k := by simpa using hj
        subst j
        exact Or.inl (by simpa using hp)
      | succ r =>
        have hr' : r<as.length := by simpa using hr
        refine Or.inr ⟨r*L+k,?_,(ih hs _).mpr ⟨r,hr',k,hk,rfl,?_⟩⟩
        · rw [Nat.succ_mul] at hj;omega
        · simpa only [List.getD_cons_succ] using hp

theorem tableToken_at {D L : Nat} {ds : List Descriptor} (hd : ∀ d∈ds,descriptorGood D L d) (t code : Nat) :
    TokenAt (tableTokens ds) t code ↔ TokenAt unitTokens t code ∨
      ∃ r<ds.length,∃ k<L,t=11+r*L+k∧TokenAt (descriptorTokens (ds.getD r dummyDesc)) k code := by
  rw [tableTokens,token_at_append,show unitTokens.length=11 from rfl]
  have hl : ∀ x∈ds.map descriptorTokens,x.length=L := by
    intro x hx;obtain ⟨d,hdr,rfl⟩:=List.mem_map.mp hx;exact descriptorTokens_length (hd d hdr)
  constructor
  · rintro (h|⟨j,hj,h⟩)
    · exact Or.inl h
    · obtain ⟨r,hr,k,hk,he,hp⟩:=(flatten_token_at _ L hl j code).mp h
      rw [List.length_map] at hr
      rw [getD_map_in _ _ dummyDesc [] hr] at hp
      exact Or.inr ⟨r,hr,k,hk,by omega,hp⟩
  · rintro (h|⟨r,hr,k,hk,he,hp⟩)
    · exact Or.inl h
    · refine Or.inr ⟨r*L+k,by omega,(flatten_token_at _ L hl _ _).mpr ⟨r,by simpa using hr,k,hk,rfl,?_⟩⟩
      rw [getD_map_in _ _ dummyDesc [] hr]
      exact hp

theorem lit_token_range (l : Literal) : ∀ x∈litTokens l,x≤5 := by
  intro x hx
  cases h : l.positive <;> simp [litTokens,h] at hx <;> omega

theorem clause_token_range (c : List Literal) : ∀ x∈clauseTokens c,x≤5 := by
  intro x hx
  simp [clauseTokens] at hx
  rcases hx with h|h|h
  · omega
  · obtain ⟨w,⟨l,hl,rfl⟩,hw⟩:=h
    exact lit_token_range l x hw
  · omega

theorem table_token_range (ds : List Descriptor) : ∀ x∈tableTokens ds,x≤5 := by
  rw [tableTokens_actual]
  intro x hx
  obtain ⟨w,hw,hx⟩:=List.mem_flatten.mp hx
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hw
  exact clause_token_range c x hx

theorem tokenWord_length (code : Nat) (hc : code≤5) : (tokenWord code).length=3 := by
  have h : code=0∨code=1∨code=2∨code=3∨code=4∨code=5:=by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem render_length (xs : List Nat) (hs : ∀ x∈xs,x≤5) : (renderTokens xs).length=3*xs.length := by
  unfold renderTokens
  rw [flatten_fixed_length _ 3 (by intro w hw;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hw;exact tokenWord_length x (hs x hx)),List.length_map,Nat.mul_comm]

theorem render_coordinate (xs : List Nat) (hs : ∀ x∈xs,x≤5) {t off : Nat}
    (ht : t<xs.length) (ho : off<3) :
    bitAt (renderTokens xs) (3*t+off) ↔ bitAt (tokenWord (xs.getD t 6)) off := by
  induction xs generalizing t with
  | nil => simp at ht
  | cons a as ih =>
    have ha := tokenWord_length a (hs a (by simp))
    cases t with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,List.getD_cons_zero]
      change bitAt (tokenWord a++renderTokens as) off ↔ bitAt (tokenWord a) off
      unfold bitAt
      rw [append_getD_left _ _ _ (by omega)]
    | succ t =>
      have ht' : t<as.length := by simpa using ht
      have he : 3*(t+1)+off=(tokenWord a).length+(3*t+off) := by rw [ha,Nat.mul_add,Nat.mul_one];omega
      rw [he]
      change bitAt (tokenWord a++renderTokens as) ((tokenWord a).length+(3*t+off)) ↔ _
      unfold bitAt
      rw [append_getD_right]
      exact ih (fun x hx=>hs x (by simp [hx])) ht'

/-- Full literal marked emitter agrees on every actual standard raw bit
with the genuine unary-token native CNF encoding, given valid represented
fixed-size clause descriptors. -/
theorem emit_formula_native_exact {D L : Nat} {ds : List Descriptor} (hd : ∀ d∈ds,descriptorGood D L d)
    (j : Nat) :
    Eval listModel (emitEnv ds.length L D j) (fun _=>tableWire D ds) emitFormula ↔
    bitAt (encodeCNF (descriptorCNF ds)) j := by
  rw [emit_formula_local]
  let xs:=tableTokens ds
  let marker:=3*(11+ds.length*L)
  have hxs : xs.length=11+ds.length*L := tableTokens_length hd
  have hrange : ∀ x∈xs,x≤5 := table_token_range ds
  have hlen : (renderTokens xs).length=marker := by rw [render_length _ hrange,hxs]
  have hraw : encodeCNF (descriptorCNF ds)=mark (renderTokens xs) := by
    rw [mark,show xs=cnfTokens (descriptorCNF ds) from tableTokens_actual ds,render_cnf]
  rw [hraw]
  unfold EmitLocal
  change (j=marker∨_) ↔ _
  constructor
  · rintro (rfl|⟨t,ht,off,ho,he,code,hcode,hbit,hsel⟩)
    · unfold bitAt
      rw [← hlen]
      simp [mark,List.getD_eq_getElem?_getD,List.getElem?_append_right]
    · have ht' : t<xs.length := by omega
      have hj : j<marker := by rw [he];unfold marker;omega
      have htok : TokenAt xs t code := by
        apply (tableToken_at hd t code).mpr
        rcases hsel with h|⟨r,hr,k,hk,he,hh⟩
        · exact Or.inl h
        · have hdf:=hd _ (getD_mem (d:=dummyDesc) hr)
          exact Or.inr ⟨r,hr,k,hk,he,(row_formula_exact_table D L k code ds hr hdf (by omega)).mp hh⟩
      unfold bitAt at *
      rw [mark_getD_data (by omega : j<(renderTokens xs).length),he]
      change bitAt (renderTokens xs) (3*t+off)
      rw [render_coordinate xs hrange ht' (by omega),htok.2]
      exact (token_bit_exact code off hcode ho).mp hbit
  · intro h
    by_cases he : j=marker
    · exact Or.inl he
    · right
      have hj : j<marker := by
        by_cases hh : j<marker
        · exact hh
        · exfalso
          have hbig : (mark (renderTokens xs)).length≤j := by simp [mark,hlen];omega
          unfold bitAt at h
          simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hbig] at h
      let t:=j/3
      let off:=j%3
      let code:=xs.getD t 6
      have hdiv : j=3*t+off := (Nat.mod_add_div j 3).symm.trans (by unfold t off;omega)
      have ho : off≤2 := by have := Nat.mod_lt j (by decide : 0<3);exact Nat.le_of_lt_succ this
      have ht : t<xs.length := by rw [hxs];unfold marker at hj;omega
      have hcode : code≤5 := hrange _ (getD_mem ht)
      have hbit : TokenBit code off := by
        apply (token_bit_exact code off hcode ho).mpr
        unfold bitAt at h
        rw [mark_getD_data (by omega : j<(renderTokens xs).length),hdiv] at h
        exact (render_coordinate xs hrange ht (by omega)).mp h
      have htok : TokenAt xs t code := ⟨ht,rfl⟩
      refine ⟨t,by omega,off,ho,hdiv,code,hcode,hbit,?_⟩
      rcases (tableToken_at hd t code).mp htok with h|⟨r,hr,k,hk,he,htok⟩
      · exact Or.inl h
      · have hdf:=hd _ (getD_mem (d:=dummyDesc) hr)
        exact Or.inr ⟨r,hr,k,hk,he,(row_formula_exact_table D L k code ds hr hdf (by omega)).mpr htok⟩


#print axioms pad_sat
#print axioms shift_sat
#print axioms false_units_sat
#print axioms pad_counts
#print axioms pad_counts_unique
#print axioms fill_exact
#print axioms render_append
#print axioms render_flatten
#print axioms render_lit
#print axioms render_clause
#print axioms render_cnf
#print axioms lit_tokens_length
#print axioms clause_pad_length
#print axioms paddedAt_length
#print axioms paddedAt_sat
#print axioms paddedCNF_exact
#print axioms padded_sat_exists
#print axioms padded_native_sat
#print axioms tri_double
#print axioms prefix_double
#print axioms prefix_double_exact
#print axioms tailPrefix_succ
#print axioms tailTokens_succ
#print axioms tailTokens_length
#print axioms record_tokens_layout
#print axioms record_tokens_length
#print axioms token_at_append
#print axioms token_at_single
#print axioms lit_token_at
#print axioms tail_token_at
#print axioms tail_uniform
#print axioms record_data_actual
#print axioms record_data_length
#print axioms token_append_shift
#print axioms token_shift_zero
#print axioms shifted_single
#print axioms seg_at_exact
#print axioms record_address_exact
#print axioms seg_bound_exact
#print axioms record_bound_exact
#print axioms record_formula_bound
#print axioms record_formula_exact
#print axioms record_formula_scoped
#print axioms descriptor_wire_good
#print axioms table_wire_good
#print axioms table_field_bit
#print axioms row_formula_exact_table
#print axioms token_bit_exact
#print axioms unit_tokens_actual
#print axioms unit_token_cases
#print axioms unit_token_cases_explicit
#print axioms emit_formula_local
#print axioms emit_formula_scoped
#print axioms emit_v0_exists
#print axioms descriptorTokens_length
#print axioms tableTokens_actual
#print axioms flatten_fixed_length
#print axioms tableTokens_length
#print axioms flatten_token_at
#print axioms tableToken_at
#print axioms lit_token_range
#print axioms clause_token_range
#print axioms table_token_range
#print axioms tokenWord_length
#print axioms render_length
#print axioms render_coordinate
#print axioms emit_formula_native_exact

end PaperI.PrefixRecord
