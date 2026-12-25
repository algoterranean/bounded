import PaperILiveProof
import PaperII

/-! Native fixed-width prefix CNF components. The CNF tokens and verifier
are exactly the Paper II native parser, not a substitute encoding. -/
set_option linter.unusedSimpArgs false
namespace PaperI.PrefixCNF
open ATG.PaperII

def pos (i : Nat) : Literal := ⟨i,true⟩
def neg (i : Nat) : Literal := ⟨i,false⟩
def LTrue (a : Nat→Bool) (l : Literal) : Prop := a l.zeroBasedName=l.positive
def ClauseSat (a : Nat→Bool) (c : List Literal) : Prop := ∃ l∈c,LTrue a l
def CNFSat (a : Nat→Bool) (f : CNF) : Prop := ∀ c∈f,ClauseSat a c

theorem clause_pos (a : Nat→Bool) (i : Nat) : ClauseSat a [pos i] ↔ a i=true := by simp [ClauseSat,LTrue,pos]
theorem clause_neg (a : Nat→Bool) (i : Nat) : ClauseSat a [neg i] ↔ a i=false := by simp [ClauseSat,LTrue,neg]
theorem clause_pair (a : Nat→Bool) (l m : Literal) :
    ClauseSat a [l,m] ↔ LTrue a l ∨ LTrue a m := by simp [ClauseSat]
theorem clause_cons (a : Nat→Bool) (l : Literal) (c : List Literal) :
    ClauseSat a (l::c) ↔ LTrue a l ∨ ClauseSat a c := by
  simp [ClauseSat]
theorem clause_map_pos (a : Nat→Bool) (xs : List Nat) :
    ClauseSat a (xs.map pos) ↔ ∃ x∈xs,a x=true := by
  constructor
  · rintro ⟨l,hl,hb⟩; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl;exact ⟨x,hx,hb⟩
  · rintro ⟨x,hx,hb⟩;exact ⟨pos x,List.mem_map.mpr ⟨x,hx,rfl⟩,hb⟩
theorem clause_map_neg (a : Nat→Bool) (xs : List Nat) :
    ClauseSat a (xs.map neg) ↔ ∃ x∈xs,a x=false := by
  constructor
  · rintro ⟨l,hl,hb⟩; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl;exact ⟨x,hx,hb⟩
  · rintro ⟨x,hx,hb⟩;exact ⟨neg x,List.mem_map.mpr ⟨x,hx,rfl⟩,hb⟩
@[simp] theorem clause_nil (a : Nat→Bool) : ¬ ClauseSat a [] := by simp [ClauseSat]
theorem cnf_append (a : Nat→Bool) (f g : CNF) :
    CNFSat a (f++g) ↔ CNFSat a f ∧ CNFSat a g := by
  simp [CNFSat]; constructor
  · intro h;exact ⟨fun c hc=>h c (Or.inl hc),fun c hc=>h c (Or.inr hc)⟩
  · rintro ⟨hf,hg⟩ c (hc|hc)
    · exact hf c hc
    · exact hg c hc

inductive Gate where
  | constant (b : Bool)
  | copy (x : Nat)
  | not (x : Nat)
  | all (xs : List Nat)
  | any (xs : List Nat)
  deriving Repr

def Gate.inputs : Gate→List Nat
  | .constant _=>[]
  | .copy x|.not x=>[x]
  | .all xs|.any xs=>xs

def Gate.value (a : Nat→Bool) : Gate→Bool
  | .constant b=>b
  | .copy x=>a x
  | .not x=>!(a x)
  | .all xs=>xs.all a
  | .any xs=>xs.any a

def Gate.clauses (y : Nat) : Gate→CNF
  | .constant b=>[[⟨y,b⟩]]
  | .copy x=>[[neg y,pos x],[pos y,neg x]]
  | .not x=>[[neg y,neg x],[pos y,pos x]]
  | .all xs=>(xs.map fun x=>[neg y,pos x])++[pos y::xs.map neg]
  | .any xs=>(xs.map fun x=>[pos y,neg x])++[neg y::xs.map pos]

theorem all_true_iff (a : Nat→Bool) (xs : List Nat) :
    (xs.all a=true) ↔ ∀ x∈xs,a x=true := List.all_eq_true
theorem any_true_iff (a : Nat→Bool) (xs : List Nat) :
    xs.any a=true ↔ ∃ x∈xs,a x=true := List.any_eq_true

/-- Exact local, unbounded-fan-in Tseitin clauses, including empty AND/OR. -/
theorem gate_clauses_exact (a : Nat→Bool) (y : Nat) (g : Gate) :
    CNFSat a (g.clauses y) ↔ a y=g.value a := by
  cases g with
  | constant b => simp [Gate.clauses,Gate.value,CNFSat,ClauseSat,LTrue]
  | copy x =>
    simp [Gate.clauses,Gate.value,CNFSat,clause_pair,LTrue,pos,neg]
    cases a y <;> cases a x <;> simp
  | not x =>
    simp [Gate.clauses,Gate.value,CNFSat,clause_pair,LTrue,pos,neg]
    cases a y <;> cases a x <;> simp
  | all xs =>
    rw [Gate.clauses,cnf_append]
    simp only [CNFSat,List.mem_map,List.mem_singleton]
    simp [clause_pair,clause_cons,clause_map_neg,LTrue,pos,neg,Gate.value]
    cases hy : a y with
    | false => simp [hy]
    | true =>
      simp [hy,List.all_eq_true]
  | any xs =>
    rw [Gate.clauses,cnf_append]
    simp only [CNFSat,List.mem_map,List.mem_singleton]
    simp [clause_pair,clause_cons,clause_map_pos,LTrue,pos,neg,Gate.value]
    cases hy : a y with
    | false => simp [hy]
    | true =>
      simp [hy,List.any_eq_true]

inductive Expr where
  | atom (i : Nat)
  | constant (b : Bool)
  | not (e : Expr)
  | all (n : Nat) (es : Fin n→Expr)
  | any (n : Nat) (es : Fin n→Expr)

def Expr.eval (u : Nat→Bool) : Expr→Bool
  | .atom i=>u i
  | .constant b=>b
  | .not e=> !(e.eval u)
  | .all n es=>(List.ofFn fun i:Fin n=>(es i).eval u).all id
  | .any n es=>(List.ofFn fun i:Fin n=>(es i).eval u).any id

def span (B d : Nat) := (B+1)^d
def childBase (B d base j : Nat) := base+1+j*span B d

def Well (W B : Nat) : Nat→Expr→Prop
  | _,.atom i=>i<W
  | _,.constant _=>True
  | 0,.not _|0,.all _ _|0,.any _ _=>False
  | d+1,.not e=>1≤B ∧ Well W B d e
  | d+1,.all n es|d+1,.any n es=>n≤B ∧ ∀ i,Well W B d (es i)

def compile (B : Nat) : Nat→Nat→Expr→CNF
  | _,base,.atom i=>Gate.clauses base (.copy i)
  | _,base,.constant b=>Gate.clauses base (.constant b)
  | 0,base,.not _|0,base,.all _ _|0,base,.any _ _=>Gate.clauses base (.constant false)
  | d+1,base,.not e=>Gate.clauses base (.not (childBase B d base 0))++compile B d (childBase B d base 0) e
  | d+1,base,.all n es=>
    Gate.clauses base (.all (List.ofFn fun i:Fin n=>childBase B d base i.val))++
      (List.ofFn fun i:Fin n=>compile B d (childBase B d base i.val) (es i)).flatten
  | d+1,base,.any n es=>
    Gate.clauses base (.any (List.ofFn fun i:Fin n=>childBase B d base i.val))++
      (List.ofFn fun i:Fin n=>compile B d (childBase B d base i.val) (es i)).flatten

theorem span_pos (B d : Nat) : 0<span B d := Nat.pow_pos (by omega)
theorem child_lo (B d base j : Nat) : base<childBase B d base j := by unfold childBase;omega
theorem child_hi {B d base j : Nat} (hj : j<B) :
    childBase B d base j+span B d≤base+span B (d+1) := by
  unfold childBase span
  rw [Nat.pow_succ]
  have hp : 1≤(B+1)^d := Nat.pow_pos (by omega)
  have hm : (j+1)*(B+1)^d≤B*(B+1)^d := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,Nat.one_mul] at hm
  rw [Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_comm B ((B+1)^d)] at hm
  omega

theorem cnf_flatten_ofFn (a : Nat→Bool) {n : Nat} (fs : Fin n→CNF) :
    CNFSat a (List.ofFn fs).flatten ↔ ∀ i,CNFSat a (fs i) := by
  constructor
  · intro h i c hc
    apply h c
    exact List.mem_flatten.mpr ⟨fs i,List.mem_ofFn.mpr ⟨i,rfl⟩,hc⟩
  · intro h c hc
    obtain ⟨f,hf,hc⟩:=List.mem_flatten.mp hc
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hf
    exact h i c hc

theorem all_ofFn_congr {n : Nat} {a b : Fin n→Bool} (h : ∀ i,a i=b i) :
    (List.ofFn a).all id=(List.ofFn b).all id := by
  have he : a=b := funext h
  rw [he]

theorem any_ofFn_congr {n : Nat} {a b : Fin n→Bool} (h : ∀ i,a i=b i) :
    (List.ofFn a).any id=(List.ofFn b).any id := by
  have he : a=b := funext h
  rw [he]

theorem gate_all_ofFn (a : Nat→Bool) {n : Nat} (f : Fin n→Nat) :
    (Gate.all (List.ofFn f)).value a=(List.ofFn fun i=>a (f i)).all id := by
  apply Bool.eq_iff_iff.mpr
  simp only [Gate.value,List.all_eq_true,List.mem_ofFn,id_eq]
  constructor
  · intro h x hx
    obtain ⟨i,rfl⟩:=hx
    exact h _ ⟨i,rfl⟩
  · intro h x hx
    obtain ⟨i,rfl⟩:=hx
    exact h _ ⟨i,rfl⟩

theorem gate_any_ofFn (a : Nat→Bool) {n : Nat} (f : Fin n→Nat) :
    (Gate.any (List.ofFn f)).value a=(List.ofFn fun i=>a (f i)).any id := by
  apply Bool.eq_iff_iff.mpr
  simp only [Gate.value,List.any_eq_true,List.mem_ofFn,id_eq]
  constructor
  · rintro ⟨x,⟨i,rfl⟩,h⟩;exact ⟨_,⟨i,rfl⟩,h⟩
  · rintro ⟨x,⟨i,rfl⟩,h⟩;exact ⟨_,⟨i,rfl⟩,h⟩

/-- Soundness of the actual explicit gate tree, with unbounded fan-in.
Every gate root is constrained by its actual clauses. -/
theorem compile_sound (W B d base : Nat) (e : Expr) (a : Nat→Bool)
    (hw : Well W B d e) (hs : CNFSat a (compile B d base e)) : a base=e.eval a := by
  induction d generalizing base e with
  | zero =>
    cases e <;> simp [Well] at hw
    · simpa [compile,gate_clauses_exact,Gate.value,Expr.eval] using hs
    · simpa [compile,gate_clauses_exact,Gate.value,Expr.eval] using hs
  | succ d ih =>
    cases e with
    | atom x => simpa [compile,gate_clauses_exact,Gate.value,Expr.eval] using hs
    | constant b => simpa [compile,gate_clauses_exact,Gate.value,Expr.eval] using hs
    | not e =>
      rw [compile,cnf_append,gate_clauses_exact] at hs
      simpa [Gate.value,Expr.eval,ih _ _ hw.2 hs.2] using hs.1
    | all n es =>
      rw [compile,cnf_append,gate_clauses_exact,cnf_flatten_ofFn] at hs
      rw [gate_all_ofFn] at hs
      rw [Expr.eval,hs.1]
      exact all_ofFn_congr (fun j=>ih _ _ (hw.2 j) (hs.2 j))
    | any n es =>
      rw [compile,cnf_append,gate_clauses_exact,cnf_flatten_ofFn] at hs
      rw [gate_any_ofFn] at hs
      rw [Expr.eval,hs.1]
      exact any_ofFn_congr (fun j=>ih _ _ (hw.2 j) (hs.2 j))

theorem eval_local (W B d : Nat) (e : Expr) (hw : Well W B d e)
    (a b : Nat→Bool) (h : ∀ j<W,a j=b j) : e.eval a=e.eval b := by
  induction d generalizing e with
  | zero => cases e <;> simp [Well] at hw <;> simp [Expr.eval,h,hw]
  | succ d ih =>
    cases e with
    | atom x => exact h x hw
    | constant v => rfl
    | not e => simp [Expr.eval,ih e hw.2]
    | all n es => exact all_ofFn_congr (fun i=>ih (es i) (hw.2 i))
    | any n es => exact any_ofFn_congr (fun i=>ih (es i) (hw.2 i))

def Agree (W B d base : Nat) (a b : Nat→Bool) : Prop :=
  ∀ j,j<W ∨ (base≤j ∧ j<base+span B d)→a j=b j

theorem agree_root {W B d base : Nat} {a b : Nat→Bool} (h : Agree W B d base a b) :
    a base=b base := h base (Or.inr ⟨by omega,by have := span_pos B d;omega⟩)

theorem agree_child {W B d base j : Nat} {a b : Nat→Bool} (hj : j<B)
    (h : Agree W B (d+1) base a b) : Agree W B d (childBase B d base j) a b := by
  intro x hx
  apply h x
  rcases hx with hx|⟨hx,hy⟩
  · exact Or.inl hx
  · have hlo := child_lo B d base j
    have hhi := child_hi hj (base:=base) (d:=d)
    right;omega

theorem compile_local (W B d base : Nat) (e : Expr) (hw : Well W B d e)
    (a b : Nat→Bool) (h : Agree W B d base a b) :
    CNFSat a (compile B d base e) ↔ CNFSat b (compile B d base e) := by
  induction d generalizing base e with
  | zero =>
    cases e <;> simp [Well] at hw
    · simp [compile,gate_clauses_exact,Gate.value,agree_root h,h _ (Or.inl hw)]
    · simp [compile,gate_clauses_exact,Gate.value,agree_root h]
  | succ d ih =>
    cases e with
    | atom x => simp [compile,gate_clauses_exact,Gate.value,agree_root h,h x (Or.inl hw)]
    | constant v => simp [compile,gate_clauses_exact,Gate.value,agree_root h]
    | not e =>
      have hh := agree_child (j:=0) (by have := hw.1;omega) h
      simp only [compile,cnf_append,gate_clauses_exact,Gate.value,agree_root h,agree_root hh,ih _ _ hw.2 hh]
    | all n es =>
      have he : ∀ i : Fin n,Agree W B d (childBase B d base i.val) a b :=
        fun i=>agree_child (by have := i.isLt;have := hw.1;omega) h
      simp only [compile,cnf_append,gate_clauses_exact,cnf_flatten_ofFn,gate_all_ofFn,agree_root h]
      rw [all_ofFn_congr (fun i=>agree_root (he i))]
      simp only [ih _ _ (hw.2 _) (he _)]
    | any n es =>
      have he : ∀ i : Fin n,Agree W B d (childBase B d base i.val) a b :=
        fun i=>agree_child (by have := i.isLt;have := hw.1;omega) h
      simp only [compile,cnf_append,gate_clauses_exact,cnf_flatten_ofFn,gate_any_ofFn,agree_root h]
      rw [any_ofFn_congr (fun i=>agree_root (he i))]
      simp only [ih _ _ (hw.2 _) (he _)]

def InChild (B d base i x : Nat) : Prop := childBase B d base i≤x ∧ x<childBase B d base i+span B d

theorem child_disjoint {B d base i j x : Nat}
    (hi : InChild B d base i x) (hj : InChild B d base j x) : i=j := by
  unfold InChild childBase at hi hj
  by_cases he : i<j
  · have hm : (i+1)*span B d≤j*span B d := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hm
    omega
  · by_cases he' : j<i
    · have hm : (j+1)*span B d≤i*span B d := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul,Nat.one_mul] at hm
      omega
    · omega

/-- Construct the union of disjoint child assignments and reserve its
parent gate. All addresses outside the entire child region copy u. -/
noncomputable def merge (B d base n : Nat) (u : Nat→Bool) (v : Fin n→Nat→Bool)
    (out : Bool) (x : Nat) : Bool := by
  classical
  exact if x=base then out else if h : ∃ i : Fin n,InChild B d base i.val x then v h.choose x else u x

theorem merge_root (B d base n : Nat) (u : Nat→Bool) (v : Fin n→Nat→Bool) (out : Bool) :
    merge B d base n u v out base=out := by simp [merge]

theorem merge_child (B d base n : Nat) (u : Nat→Bool) (v : Fin n→Nat→Bool) (out : Bool)
    (i : Fin n) (x : Nat) (hi : InChild B d base i.val x) :
    merge B d base n u v out x=v i x := by
  classical
  have hlo := child_lo B d base i.val
  have hne : x≠base := by have := hi.1;omega
  have hex : ∃ j : Fin n,InChild B d base j.val x := ⟨i,hi⟩
  unfold merge
  simp only [if_neg hne,dif_pos hex]
  have he : hex.choose=i := Fin.ext (child_disjoint hex.choose_spec hi)
  rw [he]

theorem merge_outside (B d base n : Nat) (u : Nat→Bool) (v : Fin n→Nat→Bool) (out : Bool)
    (hn : n≤B) (x : Nat) (hx : x<base ∨ base+span B (d+1)≤x) :
    merge B d base n u v out x=u x := by
  classical
  have hne : x≠base := by have := span_pos B (d+1);omega
  have hnot : ¬ ∃ i : Fin n,InChild B d base i.val x := by
    rintro ⟨i,hi⟩
    have hlo := child_lo B d base i.val
    have hhi := child_hi (B:=B) (d:=d) (base:=base) (j:=i.val) (by have := i.isLt;omega)
    have := hi.1;have := hi.2
    omega
  simp [merge,hne,hnot]

theorem merge_agree_child {W B d base n : Nat} (hW : W≤base)
    (u : Nat→Bool) (v : Fin n→Nat→Bool) (out : Bool) (hn : n≤B)
    (hv : ∀ (i : Fin n) x,x<childBase B d base (i:Nat)→v i x=u x) (i : Fin n) :
    Agree W B d (childBase B d base i.val) (merge B d base n u v out) (v i) := by
  intro x hx
  rcases hx with hx|hx
  · have hlo := child_lo B d base i.val
    rw [merge_outside B d base n u v out hn x (Or.inl (by omega)),hv i x (by omega)]
  · exact merge_child B d base n u v out i x hx

/-- Standard semantic extension exists without assigning any unseen input
bits. All child gate-address ranges are disjoint. -/
theorem compile_complete (W B d base : Nat) (e : Expr) (hw : Well W B d e) (hW : W≤base)
    (u : Nat→Bool) :
    ∃ a : Nat→Bool,(∀ j,j<base ∨ base+span B d≤j→a j=u j) ∧
      a base=e.eval u ∧ CNFSat a (compile B d base e) := by
  classical
  induction d generalizing base e with
  | zero =>
    cases e <;> simp only [Well] at hw
    · rename_i x
      let a:=fun j=>if j=base then u x else u j
      refine ⟨a,?_,by simp [a,Expr.eval],?_⟩
      · intro j hj;have hh : j≠base := by have := span_pos B 0;omega
        simp [a,hh]
      · rw [compile,gate_clauses_exact]
        have hx : x≠base := by omega
        simp [a,Gate.value,hx]
    · rename_i b
      let a := fun j=>if j=base then b else u j
      refine ⟨a,?_,by simp [a,Expr.eval],by simp [compile,gate_clauses_exact,Gate.value,a]⟩
      intro j hj;have hh : j≠base := by have := span_pos B 0;omega
      simp [a,hh]
  | succ d ih =>
    cases e with
    | atom x =>
      let a:=fun j=>if j=base then u x else u j
      refine ⟨a,?_,by simp [a,Expr.eval],?_⟩
      · intro j hj;have hh : j≠base := by have := span_pos B (d+1);omega
        simp [a,hh]
      · rw [compile,gate_clauses_exact]
        have hx : x≠base := by have : x<W := hw;omega
        simp [a,Gate.value,hx]
    | constant b =>
      let a:=fun j=>if j=base then b else u j
      refine ⟨a,?_,by simp [a,Expr.eval],by simp [compile,gate_clauses_exact,Gate.value,a]⟩
      intro j hj;have hh : j≠base := by have := span_pos B (d+1);omega
      simp [a,hh]
    | not e =>
      let cb:=childBase B d base 0
      have hc : W≤cb := by have := child_lo B d base 0;omega
      obtain ⟨v,hv,hroot,hs⟩:=ih cb e hw.2 hc
      let vs : Fin 1→Nat→Bool := fun _=>v
      let out := (Expr.not e).eval u
      let a := merge B d base 1 u vs out
      have hn : 1≤B := hw.1
      have hv' : ∀ (i : Fin 1) x,x<childBase B d base i.val→vs i x=u x := by
        intro i x hx
        have he : i.val=0 := by have := i.isLt;omega
        rw [he] at hx
        exact hv x (Or.inl hx)
      have hAg := merge_agree_child hW u vs out hn hv' (0:Fin 1)
      change Agree W B d cb a v at hAg
      refine ⟨a,merge_outside B d base 1 u vs out hn,merge_root B d base 1 u vs out,?_⟩
      rw [compile,cnf_append,gate_clauses_exact]
      refine ⟨?_,(compile_local W B d cb e hw.2 a v hAg).mpr hs⟩
      change a base= !(a cb)
      rw [agree_root hAg,hroot,show a base=out from merge_root B d base 1 u vs out]
      rfl
    | all n es =>
      have hn : n≤B := hw.1
      have hex : ∀ i : Fin n,∃ v : Nat→Bool,
          (∀ x,x<childBase B d base i.val ∨ childBase B d base i.val+span B d≤x→v x=u x) ∧
          v (childBase B d base i.val)=(es i).eval u ∧
          CNFSat v (compile B d (childBase B d base i.val) (es i)) :=
        fun i=>ih _ _ (hw.2 i) (by have := child_lo B d base i.val;omega)
      let vs : Fin n→Nat→Bool := fun i=>(hex i).choose
      let out := (Expr.all n es).eval u
      let a := merge B d base n u vs out
      have hv : ∀ (i : Fin n) x,x<childBase B d base i.val→vs i x=u x := fun i x hx=>(hex i).choose_spec.1 x (Or.inl hx)
      have hAg : ∀ i,Agree W B d (childBase B d base i.val) a (vs i) := merge_agree_child hW u vs out hn hv
      refine ⟨a,merge_outside B d base n u vs out hn,merge_root B d base n u vs out,?_⟩
      rw [compile,cnf_append,gate_clauses_exact,cnf_flatten_ofFn,gate_all_ofFn]
      refine ⟨?_,fun i=>(compile_local W B d _ (es i) (hw.2 i) a (vs i) (hAg i)).mpr (hex i).choose_spec.2.2⟩
      rw [show a base=out from merge_root B d base n u vs out,show out=(List.ofFn fun i=>(es i).eval u).all id from rfl]
      exact all_ofFn_congr (fun i=>((agree_root (hAg i)).trans (hex i).choose_spec.2.1).symm)
    | any n es =>
      have hn : n≤B := hw.1
      have hex : ∀ i : Fin n,∃ v : Nat→Bool,
          (∀ x,x<childBase B d base i.val ∨ childBase B d base i.val+span B d≤x→v x=u x) ∧
          v (childBase B d base i.val)=(es i).eval u ∧
          CNFSat v (compile B d (childBase B d base i.val) (es i)) :=
        fun i=>ih _ _ (hw.2 i) (by have := child_lo B d base i.val;omega)
      let vs : Fin n→Nat→Bool := fun i=>(hex i).choose
      let out := (Expr.any n es).eval u
      let a := merge B d base n u vs out
      have hv : ∀ (i : Fin n) x,x<childBase B d base i.val→vs i x=u x := fun i x hx=>(hex i).choose_spec.1 x (Or.inl hx)
      have hAg : ∀ i,Agree W B d (childBase B d base i.val) a (vs i) := merge_agree_child hW u vs out hn hv
      refine ⟨a,merge_outside B d base n u vs out hn,merge_root B d base n u vs out,?_⟩
      rw [compile,cnf_append,gate_clauses_exact,cnf_flatten_ofFn,gate_any_ofFn]
      refine ⟨?_,fun i=>(compile_local W B d _ (es i) (hw.2 i) a (vs i) (hAg i)).mpr (hex i).choose_spec.2.2⟩
      rw [show a base=out from merge_root B d base n u vs out,show out=(List.ofFn fun i=>(es i).eval u).any id from rfl]
      exact any_ofFn_congr (fun i=>((agree_root (hAg i)).trans (hex i).choose_spec.2.1).symm)

def rawCNF (W B d : Nat) (e : Expr) : CNF := compile B d W e++[[pos W]]

theorem rawCNF_iff (W B d : Nat) (e : Expr) (hw : Well W B d e) :
    (∃ a : Nat→Bool,CNFSat a (rawCNF W B d e)) ↔ ∃ u : Nat→Bool,e.eval u=true := by
  constructor
  · rintro ⟨a,ha⟩
    rw [rawCNF,cnf_append] at ha
    have hy : a W=true := (clause_pos _ _).mp (ha.2 _ (by simp))
    exact ⟨a,(compile_sound W B d W e a hw ha.1).symm.trans hy⟩
  · rintro ⟨u,hu⟩
    obtain ⟨a,_,ha,hs⟩:=compile_complete W B d W e hw (by omega) u
    refine ⟨a,(cnf_append a _ _).mpr ⟨hs,?_⟩⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    subst c
    exact (clause_pos a W).mpr (ha.trans hu)

def wordVal (w : Word) : Nat→Bool := fun i=>w.getD i false

theorem litTrue_eq (w : Word) (l : Literal) (h : l.zeroBasedName<w.length) :
    litTrue w l=true ↔ LTrue (wordVal w) l := by
  unfold litTrue LTrue wordVal
  rw [List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]

theorem verifier_cnf_exact (f : CNF) (w : Word) :
    semanticVerify f w=true ↔ w.length=formulaWidth f ∧ CNFSat (wordVal w) f := by
  unfold semanticVerify
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_⟩
    intro c hc
    obtain ⟨l,hm,ht⟩:=h c hc
    have hb : l.zeroBasedName<w.length := by rw [hl];exact Selector.literal_lt_width hc hm
    exact ⟨l,hm,(litTrue_eq w l hb).mp ht⟩
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_⟩
    intro c hc
    obtain ⟨l,hm,ht⟩:=h c hc
    have hb : l.zeroBasedName<w.length := by rw [hl];exact Selector.literal_lt_width hc hm
    exact ⟨l,hm,(litTrue_eq w l hb).mpr ht⟩

theorem native_sat_iff (f : CNF) :
    (∃ a : Nat→Bool,CNFSat a f) ↔ ∃ w : Word,RawParser.verify (encodeCNF f) (PaperI.Native.mark w)=true := by
  constructor
  · rintro ⟨a,ha⟩
    let w := List.ofFn (fun i:Fin (formulaWidth f)=>a i.val)
    refine ⟨w,?_⟩
    unfold RawParser.verify
    rw [RawParser.parse_complete,show RawParser.stripMarker (PaperI.Native.mark w)=some w from (RawParser.stripMarker_iff _ _).mpr rfl]
    apply (verifier_cnf_exact f w).mpr
    refine ⟨by simp [w],?_⟩
    intro c hc
    obtain ⟨l,hl,ht⟩:=ha c hc
    refine ⟨l,hl,?_⟩
    unfold LTrue at ht
    unfold LTrue wordVal
    have hi:=Selector.literal_lt_width hc hl
    have hi' : l.zeroBasedName<w.length := by simpa [w] using hi
    change w.getD l.zeroBasedName false=l.positive
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',Option.getD_some]
    simpa [w,List.getElem_ofFn] using ht
  · rintro ⟨w,hw⟩
    unfold RawParser.verify at hw
    rw [RawParser.parse_complete,show RawParser.stripMarker (PaperI.Native.mark w)=some w from (RawParser.stripMarker_iff _ _).mpr rfl] at hw
    exact ⟨wordVal w,(verifier_cnf_exact f w).mp hw |>.2⟩

open ATG.TwoSorted PaperI.NativeFormula PaperI.TransitionProof

def Expr.conj (e f : Expr) : Expr := .all 2 (fun j=>if j.val=0 then e else f)
def Expr.disj (e f : Expr) : Expr := .any 2 (fun j=>if j.val=0 then e else f)
theorem expr_conj (u : Nat→Bool) (e f : Expr) : (e.conj f).eval u=true ↔ e.eval u=true ∧ f.eval u=true := by
  simp [Expr.conj,Expr.eval,List.all_eq_true,List.mem_ofFn]
theorem expr_disj (u : Nat→Bool) (e f : Expr) : (e.disj f).eval u=true ↔ e.eval u=true ∨ f.eval u=true := by
  simp [Expr.disj,Expr.eval,List.any_eq_true,List.mem_ofFn]
def unknownStrings (E F : Word) (N : Nat) := traceStrings E (List.replicate N false) F

def bitExpr (E F : Word) (N s j : Nat) : Expr :=
  if s=1 then if j<N then .atom j else .constant false else .constant ((unknownStrings E F N s).getD j false)

def knownStringEq (E F : Word) (N i j : Nat) : Expr :=
  if i=j then .constant true else
  if i=1 ∨ j=1 then
    let w:=unknownStrings E F N (if i=1 then j else i)
    if w.length=N then .all N (fun t=>if w.getD t.val false then .atom t.val else .not (.atom t.val))
    else .constant false
  else .constant (decide ((show Word from unknownStrings E F N i)=(show Word from unknownStrings E F N j)))

/-- Expand the actual old-language AST; numeric bounds and addresses depend
on number parameters and supplied string lengths, never on unknown bits. -/
def expand (E F : Word) (N : Nat) (ν : NEnv listModel) : Formula→Expr
  | .falsum=>.constant false
  | .truth=>.constant true
  | .eq a b=>.constant (decide ((show Nat from evalTerm listModel ν (unknownStrings E F N) a)=(show Nat from evalTerm listModel ν (unknownStrings E F N) b)))
  | .strEq i j=>knownStringEq E F N i j
  | .le a b=>.constant (decide ((show Nat from evalTerm listModel ν (unknownStrings E F N) a)≤(show Nat from evalTerm listModel ν (unknownStrings E F N) b)))
  | .bit a s=>bitExpr E F N s (evalTerm listModel ν (unknownStrings E F N) a)
  | .not p=>.not (expand E F N ν p)
  | .and p q=>(expand E F N ν p).conj (expand E F N ν q)
  | .or p q=>(expand E F N ν p).disj (expand E F N ν q)
  | .implies p q=>(Expr.not (expand E F N ν p)).disj (expand E F N ν q)
  | .allLE b p=>.all ((show Nat from evalTerm listModel ν (unknownStrings E F N) b)+1)
      (fun i=>expand E F N (push i.val ν) p)
  | .someLE b p=>.any ((show Nat from evalTerm listModel ν (unknownStrings E F N) b)+1)
      (fun i=>expand E F N (push i.val ν) p)

theorem term_unknown (E F W : Word) (N : Nat) (hW : W.length=N) (ν : NEnv listModel) (t : NTerm) :
    evalTerm listModel ν (unknownStrings E F N) t=evalTerm listModel ν (traceStrings E W F) t := by
  induction t <;> simp_all [evalTerm,listModel,unknownStrings,traceStrings]
  split <;> try simp_all
  split <;> simp_all

theorem bitExpr_exact (E F W : Word) (N s j : Nat) (hW : W.length=N) :
    (bitExpr E F N s j).eval (wordVal W)=true ↔ bitAt (traceStrings E W F s) j := by
  by_cases hs : s=1
  · subst s
    simp [bitExpr,traceStrings,Expr.eval,wordVal,bitAt]
    by_cases hj : j<N
    · simp [hj,Expr.eval,wordVal]
    · have he : W[j]?.getD false=false := by simp [List.getElem?_eq_none (by omega : W.length≤j)]
      simp [hj,he,Expr.eval]
  · simp [bitExpr,hs,Expr.eval,unknownStrings,traceStrings,bitAt]

theorem knownStringEq_exact (E F W : Word) (N i j : Nat) (hW : W.length=N) :
    (knownStringEq E F N i j).eval (wordVal W)=true ↔ traceStrings E W F i=traceStrings E W F j := by
  by_cases hi : i=j
  · simp [knownStringEq,hi,Expr.eval]
  · by_cases hj : i=1∨j=1
    · have hs : ∀ (X : Word),
          ((if X.length=N then Expr.all N (fun t=>if X.getD t.val false then Expr.atom t.val else Expr.not (Expr.atom t.val)) else Expr.constant false).eval (wordVal W)=true)
          ↔ W=X := by
        intro X
        by_cases hX : X.length=N
        · simp [hX,Expr.eval,List.all_eq_true,List.mem_ofFn,wordVal]
          constructor
          · intro h
            apply bits_eq_of_getD (hW.trans hX.symm)
            intro t ht
            have hj' : t<N := by omega
            have he := h ⟨t,hj'⟩
            have htX : t<X.length := by omega
            simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem htX] at he ⊢
            cases hx : X[t] <;> simp [hx,Expr.eval,wordVal] at he ⊢ <;> exact he
          · intro he
            subst X
            intro i
            have hi : i.val<W.length := by have := i.isLt;omega
            cases hbit : W[i.val] <;> simp [hbit,Expr.eval,wordVal,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
        · simp [hX,Expr.eval]
          intro he;rw [← he] at hX;contradiction
      rcases hj with hi'|hj'
      · subst i
        have hj1 : j≠1 := by omega
        simpa [knownStringEq,hi,hj1,unknownStrings,traceStrings] using hs (traceStrings E W F j)
      · subst j
        have hi1 : i≠1 := hi
        have he := hs (traceStrings E W F i)
        rw [@eq_comm Word W (traceStrings E W F i)] at he
        simpa [knownStringEq,hi,hi1,unknownStrings,traceStrings] using he
    · have hi' : i≠1 := by omega
      have hj' : j≠1 := by omega
      simp [knownStringEq,hi,hj,hi',hj',unknownStrings,traceStrings,Expr.eval]

theorem expand_exact (E F W : Word) (N : Nat) (hW : W.length=N) (ν : NEnv listModel) (p : Formula) :
    (expand E F N ν p).eval (wordVal W)=true ↔ Eval listModel ν (traceStrings E W F) p := by
  induction p generalizing ν with
  | falsum => simp [expand,Expr.eval,Eval]
  | truth => simp [expand,Expr.eval,Eval]
  | eq a b => rw [expand,Expr.eval,decide_eq_true_eq,term_unknown E F W N hW ν a,term_unknown E F W N hW ν b];rfl
  | strEq i j => exact knownStringEq_exact E F W N i j hW
  | le a b => rw [expand,Expr.eval,decide_eq_true_eq,term_unknown E F W N hW ν a,term_unknown E F W N hW ν b];rfl
  | bit a s => rw [expand,bitExpr_exact E F W N _ _ hW,term_unknown E F W N hW ν];rfl
  | not p ih => simp [expand,Expr.eval,Eval,← ih ν]
  | and p q hp hq => rw [expand,expr_conj,hp,hq];rfl
  | or p q hp hq => rw [expand,expr_disj,hp,hq];rfl
  | implies p q hp hq => rw [expand,expr_disj];simp [Expr.eval,← hp ν,← hq ν,Eval]; by_cases h : (expand E F N ν p).eval (wordVal W)=true <;> simp [h]
  | allLE b p ih =>
    rw [expand,term_unknown E F W N hW ν]
    simp only [Expr.eval,List.all_eq_true,List.mem_ofFn,id_eq,Eval]
    constructor
    · intro h x hx
      let y : Nat := x
      change y≤(show Nat from evalTerm listModel ν (traceStrings E W F) b) at hx
      have hh : y<(show Nat from evalTerm listModel ν (traceStrings E W F) b)+1 := by
        omega
      exact (ih (push y ν)).mp (h _ ⟨⟨y,hh⟩,rfl⟩)
    · intro h x hx
      obtain ⟨i,rfl⟩:=hx
      exact (ih (push i.val ν)).mpr (h i.val (Nat.le_of_lt_succ i.isLt))
  | someLE b p ih =>
    rw [expand,term_unknown E F W N hW ν]
    simp only [Expr.eval,List.any_eq_true,List.mem_ofFn,id_eq,Eval]
    constructor
    · rintro ⟨x,⟨i,rfl⟩,h⟩
      exact ⟨i.val,Nat.le_of_lt_succ i.isLt,(ih (push i.val ν)).mp h⟩
    · rintro ⟨x,hx,h⟩
      let y : Nat := x
      change y≤(show Nat from evalTerm listModel ν (traceStrings E W F) b) at hx
      have hh : y<(show Nat from evalTerm listModel ν (traceStrings E W F) b)+1 := by
        omega
      exact ⟨_,⟨⟨y,hh⟩,rfl⟩,(ih (push y ν)).mpr h⟩

def Atoms (N : Nat) : Expr→Prop
  | .constant _=>True
  | .atom j=>j<N
  | .not e=>Atoms N e
  | .all _ es|.any _ es=>∀ i,Atoms N (es i)

def depth : Expr→Nat
  | .constant _|.atom _=>0
  | .not e=>depth e+1
  | .all n es|.any n es=>((List.ofFn fun i:Fin n=>depth (es i)).foldl max 0)+1

def fanout : Expr→Nat
  | .constant _|.atom _=>1
  | .not e=>max 1 (fanout e)
  | .all n es|.any n es=>max n ((List.ofFn fun i:Fin n=>fanout (es i)).foldl max 1)

theorem well_dimensions (N B d : Nat) (e : Expr)
    (ha : Atoms N e) (hb : fanout e≤B) (hd : depth e≤d) : Well N B d e := by
  induction e generalizing d with
  | constant b => cases d <;> trivial
  | atom i => cases d <;> exact ha
  | not e ih =>
    cases d with
    | zero => simp [depth] at hd
    | succ d =>
      refine ⟨?_,ih d (by exact ha) ?_ ?_⟩
      · have := (Nat.max_le.mp hb).1;omega
      · exact (Nat.max_le.mp hb).2
      · simp only [depth] at hd;omega
  | all n es ih =>
    cases d with
    | zero => simp [depth] at hd
    | succ d =>
      refine ⟨(Nat.max_le.mp hb).1,?_⟩
      intro i
      apply ih i d (ha i)
      · have hi := Selector.foldMax_ge_mem id (List.ofFn fun i:Fin n=>fanout (es i)) 1 (List.mem_ofFn.mpr ⟨i,rfl⟩)
        have hh := (Nat.max_le.mp hb).2
        exact Nat.le_trans hi hh
      · have hi := Selector.foldMax_ge_mem id (List.ofFn fun i:Fin n=>depth (es i)) 0 (List.mem_ofFn.mpr ⟨i,rfl⟩)
        change depth (es i)≤(List.ofFn fun i:Fin n=>depth (es i)).foldl max 0 at hi
        simp only [depth] at hd
        omega
  | any n es ih =>
    cases d with
    | zero => simp [depth] at hd
    | succ d =>
      refine ⟨(Nat.max_le.mp hb).1,?_⟩
      intro i
      apply ih i d (ha i)
      · have hi := Selector.foldMax_ge_mem id (List.ofFn fun i:Fin n=>fanout (es i)) 1 (List.mem_ofFn.mpr ⟨i,rfl⟩)
        have hh := (Nat.max_le.mp hb).2
        exact Nat.le_trans hi hh
      · have hi := Selector.foldMax_ge_mem id (List.ofFn fun i:Fin n=>depth (es i)) 0 (List.mem_ofFn.mpr ⟨i,rfl⟩)
        change depth (es i)≤(List.ofFn fun i:Fin n=>depth (es i)).foldl max 0 at hi
        simp only [depth] at hd
        omega

theorem bitExpr_atoms (E F : Word) (N s j : Nat) : Atoms N (bitExpr E F N s j) := by
  unfold bitExpr
  split
  · split
    · assumption
    · trivial
  · trivial

theorem knownStringEq_atoms (E F : Word) (N i j : Nat) : Atoms N (knownStringEq E F N i j) := by
  have h : ∀ w : Word,Atoms N (if w.length=N then Expr.all N (fun t=>if w.getD t.val false then .atom t.val else .not (.atom t.val)) else .constant false) := by
    intro w
    split
    · intro t
      dsimp only
      split <;> exact t.isLt
    · trivial
  unfold knownStringEq
  split
  · trivial
  · split
    · exact h _
    · trivial

theorem expand_atoms (E F : Word) (N : Nat) (ν : NEnv listModel) (p : Formula) : Atoms N (expand E F N ν p) := by
  induction p generalizing ν with
  | falsum|truth|eq|le => trivial
  | strEq => exact knownStringEq_atoms _ _ _ _ _
  | bit => exact bitExpr_atoms _ _ _ _ _
  | not p ih => exact ih ν
  | and p q hp hq|or p q hp hq =>
    intro i
    dsimp only
    split
    · exact hp ν
    · exact hq ν
  | implies p q hp hq =>
    intro i
    dsimp only
    split
    · exact hp ν
    · exact hq ν
  | allLE b p ih|someLE b p ih => intro i;exact ih _

theorem expanded_native_sat (E F : Word) (N : Nat) (ν : NEnv listModel) (p : Formula) :
    let e:=expand E F N ν p
    (∃ a : Word, RawParser.verify (encodeCNF (rawCNF N (fanout e) (depth e) e)) (PaperI.Native.mark a)=true) ↔
    ∃ W : Word,W.length=N ∧ Eval listModel ν (traceStrings E W F) p := by
  dsimp only
  let e:=expand E F N ν p
  change (∃ a : Word,RawParser.verify (encodeCNF (rawCNF N (fanout e) (depth e) e)) (PaperI.Native.mark a)=true) ↔ _
  rw [← native_sat_iff,rawCNF_iff N (fanout e) (depth e) e (well_dimensions _ _ _ _ (expand_atoms E F N ν p) (by omega) (by omega))]
  constructor
  · rintro ⟨u,hu⟩
    let W:=List.ofFn (fun i:Fin N=>u i.val)
    have hW : W.length=N := by simp [W]
    have hAg : ∀ j<N,u j=wordVal W j := by
      intro j hj
      have hj' : j<W.length := by omega
      simp [wordVal,W,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj',List.getElem_ofFn]
    have he := eval_local N (fanout e) (depth e) e
      (well_dimensions _ _ _ _ (expand_atoms E F N ν p) (by omega) (by omega)) u (wordVal W) hAg
    exact ⟨W,hW,(expand_exact E F W N hW ν p).mp (he.symm.trans hu)⟩
  · rintro ⟨W,hW,hp⟩
    exact ⟨wordVal W,(expand_exact E F W N hW ν p).mpr hp⟩

def prefixExpr (k : PaperI.Native.Kind) (q : Nat) (E F : Word) (t : Nat) : Expr :=
  let n:=F.length
  let N:=(q+2)*PaperI.Native.width q+(t+1)*(PaperI.Native.wireCodec k q n t).size+1
  expand E (PaperI.Native.mark F) N (PaperI.RankFormula.dynamicEnv q (PaperI.Native.width q) n t)
    (PaperI.RankFormula.validNativeTraceFormula k)

def prefixCNF (k : PaperI.Native.Kind) (q : Nat) (E F : Word) (t : Nat) : Word :=
  let N:=(q+2)*PaperI.Native.width q+(t+1)*(PaperI.Native.wireCodec k q F.length t).size+1
  let e:=prefixExpr k q E F t
  encodeCNF (rawCNF N (fanout e) (depth e) e)

open PaperI.Native PaperI.LiveProof

/-- For ordinary finite words the manufactured *actual raw CNF* is SAT
iff the actual supplied native prefix trace exists. -/
theorem prefix_cnf_actual {k : Kind} {C : Code} {E F : Word} {t : Nat}
    (hp : parseMarked k E=some C) :
    (∃ a : Word,RawParser.verify (prefixCNF k C.q E F t) (mark a)=true) ↔
      ∃ W : Word,checkPackedTrace k E (mark F) t W=true := by
  unfold prefixCNF prefixExpr
  have he := expanded_native_sat E (mark F) ((C.q+2)*width C.q+(t+1)*(wireCodec k C.q F.length t).size+1)
    (PaperI.RankFormula.dynamicEnv C.q (width C.q) F.length t) (PaperI.RankFormula.validNativeTraceFormula k)
  dsimp only at he
  rw [he]
  constructor
  · rintro ⟨W,_,hW⟩
    exact ⟨W,(valid_native_formula_exact hp).mp hW⟩
  · rintro ⟨W,hW⟩
    have hformula := (valid_native_formula_exact hp).mpr hW
    have hlen := (dynamic_body_local k C.q F.length t E W (mark F)).mp hformula.2
    exact ⟨W,hlen.2.2.1,hformula⟩

/-- Uniform bound on gate-tree depth from syntax alone, independent of all
numeric bounds, input lengths and unknown trace bits. -/
def formulaDepth : Formula→Nat
  | .falsum|.truth|.eq _ _|.le _ _|.bit _ _=>0
  | .strEq _ _=>2
  | .not p|.allLE _ p|.someLE _ p=>formulaDepth p+1
  | .and p q|.or p q=>max (formulaDepth p) (formulaDepth q)+1
  | .implies p q=>max (formulaDepth p+1) (formulaDepth q)+1

theorem fold_ofFn_max_bound {n X : Nat} (f : Fin n→Nat) (hf : ∀ i,f i≤X) :
    (List.ofFn f).foldl max 0≤X := by
  apply Selector.foldMax_le id _ _ _ (by omega)
  intro x hx
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
  exact hf i

theorem depth_conj (p q : Expr) : depth (p.conj q)≤max (depth p) (depth q)+1 := by
  change (List.ofFn fun i:Fin 2=>depth (if i.val=0 then p else q)).foldl max 0+1≤max (depth p) (depth q)+1
  have h := fold_ofFn_max_bound (fun i:Fin 2=>depth (if i.val=0 then p else q))
    (X:=max (depth p) (depth q)) (by intro i;dsimp only;split <;> omega)
  exact Nat.add_le_add_right h 1

theorem depth_disj (p q : Expr) : depth (p.disj q)≤max (depth p) (depth q)+1 := by
  change (List.ofFn fun i:Fin 2=>depth (if i.val=0 then p else q)).foldl max 0+1≤max (depth p) (depth q)+1
  have h := fold_ofFn_max_bound (fun i:Fin 2=>depth (if i.val=0 then p else q))
    (X:=max (depth p) (depth q)) (by intro i;dsimp only;split <;> omega)
  exact Nat.add_le_add_right h 1

theorem depth_bitExpr (E F : Word) (N s j : Nat) : depth (bitExpr E F N s j)=0 := by
  unfold bitExpr
  split
  · split <;> rfl
  · rfl

theorem depth_knownStringEq (E F : Word) (N i j : Nat) : depth (knownStringEq E F N i j)≤2 := by
  have h : ∀ w : Word,depth (if w.length=N then Expr.all N (fun t=>if w.getD t.val false then .atom t.val else .not (.atom t.val)) else .constant false)≤2 := by
    intro w
    split
    · change (List.ofFn fun t:Fin N=>depth (if w.getD t.val false then Expr.atom t.val else (Expr.atom t.val).not)).foldl max 0+1≤2
      apply Nat.add_le_add_right
      apply fold_ofFn_max_bound
      intro t;split <;> simp [depth]
    · simp [depth]
  unfold knownStringEq
  split
  · simp [depth]
  · split
    · exact h _
    · simp [depth]

theorem depth_expand (E F : Word) (N : Nat) (ν : NEnv listModel) (p : Formula) :
    depth (expand E F N ν p)≤formulaDepth p := by
  induction p generalizing ν with
  | falsum|truth|eq|le => exact Nat.le_refl 0
  | bit => rw [expand,depth_bitExpr];exact Nat.zero_le _
  | strEq => exact depth_knownStringEq _ _ _ _ _
  | not p ih => exact Nat.add_le_add_right (ih ν) 1
  | and p q ihp ihq =>
    exact Nat.le_trans (depth_conj _ _) (Nat.add_le_add_right (Nat.max_le.mpr
      ⟨Nat.le_trans (ihp ν) (Nat.le_max_left _ _),Nat.le_trans (ihq ν) (Nat.le_max_right _ _)⟩) 1)
  | or p q ihp ihq =>
    exact Nat.le_trans (depth_disj _ _) (Nat.add_le_add_right (Nat.max_le.mpr
      ⟨Nat.le_trans (ihp ν) (Nat.le_max_left _ _),Nat.le_trans (ihq ν) (Nat.le_max_right _ _)⟩) 1)
  | implies p q ihp ihq =>
    have hh : depth (.not (expand E F N ν p))≤formulaDepth p+1 := Nat.add_le_add_right (ihp ν) 1
    exact Nat.le_trans (depth_disj _ _) (Nat.add_le_add_right (Nat.max_le.mpr
      ⟨Nat.le_trans hh (Nat.le_max_left _ _),Nat.le_trans (ihq ν) (Nat.le_max_right _ _)⟩) 1)
  | allLE b p ih|someLE b p ih =>
    apply Nat.add_le_add_right
    apply fold_ofFn_max_bound
    intro i; exact ih _

theorem prefix_fixed_depth (k : Kind) (q : Nat) (E F : Word) (t : Nat) :
    depth (prefixExpr k q E F t)≤formulaDepth (PaperI.RankFormula.validNativeTraceFormula k) :=
  depth_expand _ _ _ _ _

theorem gate_support {g : Gate} {y : Nat} {c : List Literal} {l : Literal}
    (hc : c∈g.clauses y) (hl : l∈c) : l.zeroBasedName=y ∨ l.zeroBasedName∈g.inputs := by
  cases g with
  | constant b => simp [Gate.clauses] at hc;subst c;simp at hl;subst l;exact Or.inl rfl
  | copy x|not x =>
    simp [Gate.clauses] at hc
    rcases hc with rfl|rfl <;> simp at hl <;> rcases hl with rfl|rfl <;> simp [Gate.inputs,pos,neg]
  | all xs|any xs =>
    simp [Gate.clauses] at hc
    rcases hc with ⟨x,hx,rfl⟩|rfl
    · simp at hl;rcases hl with rfl|rfl <;> simp_all [Gate.inputs,pos,neg]
    · simp at hl
      rcases hl with rfl|⟨x,hx,rfl⟩ <;> simp_all [Gate.inputs,pos,neg]

theorem compile_support (N B d base : Nat) (e : Expr) (hw : Well N B d e)
    {c : List Literal} {l : Literal} (hc : c∈compile B d base e) (hl : l∈c) :
    l.zeroBasedName<N ∨ (base≤l.zeroBasedName ∧ l.zeroBasedName<base+span B d) := by
  induction d generalizing base e with
  | zero =>
    cases e <;> simp only [Well] at hw
    · have h := gate_support (g:=.copy _) hc hl
      rcases h with h|h
      · right;have := span_pos B 0;omega
      · simp [Gate.inputs] at h;left;omega
    · have h := gate_support (g:=.constant _) hc hl
      rcases h with h|h
      · right;have := span_pos B 0;omega
      · simp [Gate.inputs] at h
  | succ d ih =>
    cases e with
    | atom x =>
      have h := gate_support (g:=.copy x) hc hl
      rcases h with h|h
      · right;have := span_pos B (d+1);omega
      · simp [Gate.inputs] at h;left;have : x<N := hw;omega
    | constant b =>
      have h := gate_support (g:=.constant b) hc hl
      rcases h with h|h
      · right;have := span_pos B (d+1);omega
      · simp [Gate.inputs] at h
    | not e =>
      rw [compile,List.mem_append] at hc
      have hhi := child_hi (B:=B) (d:=d) (base:=base) (j:=0) (by have := hw.1;omega)
      have hlo := child_lo B d base 0
      rcases hc with hc|hc
      · rcases gate_support hc hl with h|h
        · right;have := span_pos B (d+1);omega
        · simp [Gate.inputs] at h
          right; have := span_pos B d;omega
      · rcases ih _ _ hw.2 hc with h|h
        · exact Or.inl h
        · right;omega
    | all n es|any n es =>
      rw [compile,List.mem_append] at hc
      rcases hc with hc|hc
      · rcases gate_support hc hl with h|h
        · right;have := span_pos B (d+1);omega
        · simp [Gate.inputs,List.mem_ofFn] at h
          obtain ⟨i,he⟩:=h
          have hlo := child_lo B d base i.val
          have hhi := child_hi (B:=B) (d:=d) (base:=base) (j:=i.val) (by have := i.isLt;have := hw.1;omega)
          right;have := span_pos B d;omega
      · obtain ⟨f,hf,hc⟩ := List.mem_flatten.mp hc
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
        have hlo := child_lo B d base i.val
        have hhi := child_hi (B:=B) (d:=d) (base:=base) (j:=i.val) (by have := i.isLt;have := hw.1;omega)
        rcases ih _ _ (hw.2 i) hc with h|h
        · exact Or.inl h
        · right;omega

theorem prefix_width_bound (N B d : Nat) (e : Expr) (hw : Well N B d e) :
    formulaWidth (rawCNF N B d e)≤N+span B d := by
  apply Selector.width_le
  intro c hc l hl
  rw [rawCNF,List.mem_append] at hc
  rcases hc with hc|hc
  · rcases compile_support N B d N e hw hc hl with h|h <;> omega
  · simp at hc;subst c;simp at hl;subst l
    have := span_pos B d
    simp [pos];omega


#print axioms clause_pos
#print axioms clause_neg
#print axioms clause_pair
#print axioms clause_cons
#print axioms clause_map_pos
#print axioms clause_map_neg
#print axioms clause_nil
#print axioms cnf_append
#print axioms all_true_iff
#print axioms any_true_iff
#print axioms gate_clauses_exact
#print axioms span_pos
#print axioms child_lo
#print axioms child_hi
#print axioms cnf_flatten_ofFn
#print axioms all_ofFn_congr
#print axioms any_ofFn_congr
#print axioms gate_all_ofFn
#print axioms gate_any_ofFn
#print axioms compile_sound
#print axioms eval_local
#print axioms agree_root
#print axioms agree_child
#print axioms compile_local
#print axioms child_disjoint
#print axioms merge_root
#print axioms merge_child
#print axioms merge_outside
#print axioms merge_agree_child
#print axioms compile_complete
#print axioms rawCNF_iff
#print axioms litTrue_eq
#print axioms verifier_cnf_exact
#print axioms native_sat_iff
#print axioms expr_conj
#print axioms expr_disj
#print axioms term_unknown
#print axioms bitExpr_exact
#print axioms knownStringEq_exact
#print axioms expand_exact
#print axioms well_dimensions
#print axioms bitExpr_atoms
#print axioms knownStringEq_atoms
#print axioms expand_atoms
#print axioms expanded_native_sat
#print axioms prefix_cnf_actual
#print axioms fold_ofFn_max_bound
#print axioms depth_conj
#print axioms depth_disj
#print axioms depth_bitExpr
#print axioms depth_knownStringEq
#print axioms depth_expand
#print axioms prefix_fixed_depth
#print axioms gate_support
#print axioms compile_support
#print axioms prefix_width_bound

end PaperI.PrefixCNF
