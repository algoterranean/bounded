import Lean
namespace NativeCircuit1129
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause
def litVal (a : Nat→Bool) (l : Lit) := a l.1 == l.2
def clauseVal (a : Nat→Bool) (c : Clause) := c.any (litVal a)
def cnfVal (a : Nat→Bool) (f : CNF) := f.all (clauseVal a)

inductive Gate where
 | input
 | constant (b : Bool)
 | neg (x : Nat)
 | conj (x y : Nat)
 | disj (x y : Nat)
 deriving Repr

def gateValue (a : Nat→Bool) (z : Nat) : Gate→Bool
 | .input => a z
 | .constant b => b
 | .neg x => !(a x)
 | .conj x y => a x && a y
 | .disj x y => a x || a y

def refs : Gate→List Nat
 | .input | .constant _ => []
 | .neg x => [x]
 | .conj x y | .disj x y => [x,y]

def gateCNF (z : Nat) : Gate→CNF
 | .input => []
 | .constant b => [[(z,b)]]
 | .neg x => [[(z,true),(x,true)],[(z,false),(x,false)]]
 | .conj x y => [[(z,false),(x,true)],[(z,false),(y,true)],[(z,true),(x,false),(y,false)]]
 | .disj x y => [[(z,true),(x,false)],[(z,true),(y,false)],[(z,false),(x,true),(y,true)]]

theorem gate_exact (a : Nat→Bool) (z : Nat) (g : Gate) :
    cnfVal a (gateCNF z g)=true ↔ a z=gateValue a z g := by
  cases g with
  | input => simp [gateCNF,gateValue,cnfVal]
  | constant b => cases b <;> cases h:a z <;> simp [gateCNF,gateValue,cnfVal,clauseVal,litVal,h]
  | neg x => cases h:a z <;> cases hx:a x <;> simp [gateCNF,gateValue,cnfVal,clauseVal,litVal,h,hx]
  | conj x y => cases h:a z <;> cases hx:a x <;> cases hy:a y <;> simp [gateCNF,gateValue,cnfVal,clauseVal,litVal,h,hx,hy]
  | disj x y => cases h:a z <;> cases hx:a x <;> cases hy:a y <;> simp [gateCNF,gateValue,cnfVal,clauseVal,litVal,h,hx,hy]

-- Explicit variable naming: a gate's output name is its zero-based row.
def blocks : Nat→List Gate→CNF
 | _,[] => []
 | z,g::gs => gateCNF z g ++ blocks (z+1) gs

theorem blocks_exact (a : Nat→Bool) (z : Nat) (gs : List Gate) :
    cnfVal a (blocks z gs)=true ↔ ∀ i (h:i<gs.length), a (z+i)=gateValue a (z+i) gs[i] := by
  induction gs generalizing z with
  | nil => simp [blocks,cnfVal]
  | cons g gs ih =>
    simp only [blocks,cnfVal,List.all_append,Bool.and_eq_true]
    change (cnfVal a (gateCNF z g)=true ∧ cnfVal a (blocks (z+1) gs)=true) ↔ _
    rw [gate_exact,ih]
    constructor
    · rintro ⟨h0,ht⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht i (by simpa using hi)
    · intro h
      refine ⟨?_,?_⟩
      · simpa using h 0 (by simp)
      · intro i hi
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (i+1) (by simpa using hi)

-- Tautology at the largest name makes exact assignment width mandatory
-- even if the highest wire is otherwise unmentioned.
def maxTag (m : Nat) : Clause := [(m,true),(m,false)]
def compile (gs : List Gate) (o m : Nat) : CNF :=
    blocks 0 gs ++ [[(o,true)],maxTag m]

theorem compile_exact (a : Nat→Bool) (gs : List Gate) (o m : Nat) :
  cnfVal a (compile gs o m)=true ↔
  (∀ i (h:i<gs.length),a i=gateValue a i gs[i]) ∧ a o=true := by
  simp only [compile,cnfVal,List.all_append,Bool.and_eq_true]
  change (cnfVal a (blocks 0 gs)=true ∧ cnfVal a [[(o,true)],maxTag m]=true) ↔ _
  rw [blocks_exact]
  cases h:a m <;> simp [cnfVal,clauseVal,litVal,maxTag,h]

theorem gate_local (g : Gate) (z : Nat) (a b : Nat→Bool)
    (h0:a z=b z) (h:∀ i∈refs g,a i=b i) : gateValue a z g=gateValue b z g := by
  cases g <;> simp_all [gateValue,refs]

theorem gate_local_noninput (g : Gate) (z : Nat) (a b : Nat→Bool)
    (hn:g≠.input) (h:∀ i∈refs g,a i=b i) : gateValue a z g=gateValue b z g := by
  cases g <;> simp_all [gateValue,refs]

theorem gate_lit_bound (g : Gate) (z m : Nat) (hz:z≤m) (h:∀ i∈refs g,i≤m) :
    ∀ c∈gateCNF z g,∀ l∈c,l.1≤m := by
  cases g <;> simp_all [gateCNF,refs]

theorem gate_size (g : Gate) (z : Nat) : (gateCNF z g).length≤3 ∧
    ∀ c∈gateCNF z g,c.length≤3 := by
  cases g <;> simp [gateCNF]

theorem blocks_length (z : Nat) (gs : List Gate) : (blocks z gs).length≤3*gs.length := by
  induction gs generalizing z with
  | nil => simp [blocks]
  | cons g gs ih =>
    have :=(gate_size g z).1
    have :=ih (z+1)
    simp [blocks];omega

theorem blocks_clause_size (z : Nat) (gs : List Gate) :
    ∀ c∈blocks z gs,c.length≤3 := by
  induction gs generalizing z with
  | nil => simp [blocks]
  | cons g gs ih =>
    intro c hc
    simp only [blocks,List.mem_append] at hc
    rcases hc with h|h
    · exact (gate_size g z).2 c h
    · exact ih (z+1) c h

theorem compile_length (gs : List Gate) (o m : Nat) : (compile gs o m).length≤3*gs.length+2 := by
  have h:=blocks_length 0 gs
  simp [compile];omega

theorem compile_clause_size (gs : List Gate) (o m : Nat) :
    ∀ c∈compile gs o m,c.length≤3 := by
  intro c hc
  simp only [compile,List.mem_append] at hc
  rcases hc with h|h
  · exact blocks_clause_size 0 gs c h
  · simp at h
    rcases h with rfl|rfl <;> simp [maxTag]

def litTokens (l : Lit) : List Nat := [if l.2 then 2 else 3] ++ List.replicate (l.1+1) 4 ++ [5]
def clauseTokens (c : Clause) : List Nat := [0] ++ c.flatMap litTokens ++ [1]
def tokens (f : CNF) : List Nat := f.flatMap clauseTokens
def bitsOf (t : Nat) : List Bool := [decide (t/4%2=1),decide (t/2%2=1),decide (t%2=1)]
def rawMarked (f : CNF) : List Bool := (tokens f).flatMap bitsOf ++ [true]

theorem lit_token_length (l : Lit) : (litTokens l).length=l.1+3 := by
  simp [litTokens]

theorem literal_non_delim (l : Lit) : ∀ t∈litTokens l,2≤t ∧ t≤5 := by
  cases b:l.2 <;> simp [litTokens,b,List.mem_replicate] <;> omega

theorem clause_token_bound (c : Clause) (m : Nat) (h:∀ l∈c,l.1≤m) :
    (clauseTokens c).length≤2+c.length*(m+3) := by
  induction c with
  | nil => simp [clauseTokens]
  | cons l c ih =>
    have hl:=h l (by simp)
    have hi:=ih (fun a ha=>h a (by simp [ha]))
    simp [clauseTokens,List.flatMap_cons,lit_token_length,Nat.add_mul] at hi ⊢
    omega

theorem token_size (f : CNF) (m : Nat) (h:∀ c∈f,c.length≤3 ∧ ∀ l∈c,l.1≤m) :
    (tokens f).length≤f.length*(3*m+11) := by
  induction f with
  | nil => simp [tokens]
  | cons c f ih =>
    have hc:=h c (by simp)
    have ht:=clause_token_bound c m hc.2
    have hb:=Nat.mul_le_mul_right (m+3) hc.1
    have hi:=ih (fun a ha=>h a (by simp [ha]))
    simp [tokens,List.flatMap_cons,Nat.add_mul] at hi ⊢
    omega

theorem bits_length (xs : List Nat) : (xs.flatMap bitsOf).length=3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,bitsOf,ih];omega

theorem physical_bound (f : CNF) (m : Nat) (h:∀ c∈f,c.length≤3 ∧ ∀ l∈c,l.1≤m) :
    (rawMarked f).length≤3*f.length*(3*m+11)+1 := by
  have hb := Nat.mul_le_mul_left 3 (token_size f m h)
  rw [rawMarked,List.length_append,bits_length]
  simp only [List.length_cons,List.length_nil,Nat.zero_add]
  simpa only [Nat.mul_assoc] using Nat.add_le_add_right hb 1

theorem bitsOf_exact (t : Nat) (h:t<6) :
    (bitsOf t)[0]!.toNat*4+(bitsOf t)[1]!.toNat*2+(bitsOf t)[2]!.toNat=t := by
  have ht:t=0∨t=1∨t=2∨t=3∨t=4∨t=5:=by omega
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem gate_count_physical (gs : List Gate) (o m : Nat)
    (h:∀ c∈compile gs o m,∀ l∈c,l.1≤m) :
    (rawMarked (compile gs o m)).length≤3*(3*gs.length+2)*(3*m+11)+1 := by
  have hb:=physical_bound (compile gs o m) m (fun c hc=>⟨compile_clause_size gs o m c hc,h c hc⟩)
  have h1:=Nat.mul_le_mul_left 3 (compile_length gs o m)
  have h2:=Nat.mul_le_mul_right (3*m+11) h1
  omega

def setWire (a : Nat→Bool) (z : Nat) (b : Bool) : Nat→Bool :=
  fun i=>if i=z then b else a i

def evalGates : Nat→List Gate→(Nat→Bool)→(Nat→Bool)
 | _,[],a => a
 | z,g::gs,a => evalGates (z+1) gs (setWire a z (gateValue a z g))

def Topological (z : Nat) (gs : List Gate) : Prop :=
  ∀ i (hi:i<gs.length),∀ j∈refs gs[i],j<z+i

theorem evaluation_preserves_earlier (z : Nat) (gs : List Gate) (a : Nat→Bool) (i : Nat) (hi:i<z) :
    evalGates z gs a i=a i := by
  induction gs generalizing z a with
  | nil => rfl
  | cons g gs ih =>
    rw [evalGates,ih (z+1) _ (by omega)]
    simp [setWire,show i≠z by omega]

theorem evaluation_gate_laws (z : Nat) (gs : List Gate) (a : Nat→Bool) (ht:Topological z gs) :
    ∀ i (hi:i<gs.length),evalGates z gs a (z+i)=gateValue (evalGates z gs a) (z+i) gs[i] := by
  induction gs generalizing z a with
  | nil => simp
  | cons g gs ih =>
    intro i hi
    have ht' : Topological (z+1) gs := by
      intro j hj k hk
      have h:=ht (j+1) (by simpa using hj) k (by simpa using hk)
      omega
    let b:=setWire a z (gateValue a z g)
    let v:=evalGates (z+1) gs b
    cases i with
    | zero =>
      change v z=gateValue v z g
      cases g with
      | input => rfl
      | constant x =>
        dsimp only [v]
        rw [evaluation_preserves_earlier (z+1) gs b z (by omega)]
        simp [b,setWire,gateValue]
      | neg x =>
        have hx:x<z:=ht 0 (by simp) x (by simp [refs])
        change v z= !(v x)
        dsimp only [v]
        rw [evaluation_preserves_earlier (z+1) gs b z (by omega),
            evaluation_preserves_earlier (z+1) gs b x (by omega)]
        simp [b,setWire,gateValue,show x≠z by omega]
      | conj x y =>
        have hx:x<z:=ht 0 (by simp) x (by simp [refs])
        have hy:y<z:=ht 0 (by simp) y (by simp [refs])
        change v z=(v x && v y)
        dsimp only [v]
        rw [evaluation_preserves_earlier (z+1) gs b z (by omega),
            evaluation_preserves_earlier (z+1) gs b x (by omega),
            evaluation_preserves_earlier (z+1) gs b y (by omega)]
        simp [b,setWire,gateValue,show x≠z by omega,show y≠z by omega]
      | disj x y =>
        have hx:x<z:=ht 0 (by simp) x (by simp [refs])
        have hy:y<z:=ht 0 (by simp) y (by simp [refs])
        change v z=(v x || v y)
        dsimp only [v]
        rw [evaluation_preserves_earlier (z+1) gs b z (by omega),
            evaluation_preserves_earlier (z+1) gs b x (by omega),
            evaluation_preserves_earlier (z+1) gs b y (by omega)]
        simp [b,setWire,gateValue,show x≠z by omega,show y≠z by omega]
    | succ i =>
      simpa [evalGates,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (z+1) b ht' i (by simpa using hi)

theorem evaluation_keeps_input (z : Nat) (gs : List Gate) (a : Nat→Bool)
    (i : Nat) (hi:i<gs.length) (hg:gs[i]=.input) :
    evalGates z gs a (z+i)=a (z+i) := by
  induction gs generalizing z a i with
  | nil => simp at hi
  | cons g gs ih =>
    cases i with
    | zero =>
      change g=.input at hg
      subst g
      simp only [evalGates,Nat.add_zero]
      rw [evaluation_preserves_earlier (z+1) gs _ z (by omega)]
      simp [setWire,gateValue]
    | succ i =>
      have hi' : i<gs.length := by simpa using hi
      have hh : gs[i]=.input := hg
      have h:=ih (z+1) (setWire a z (gateValue a z g)) i (by simpa using hi) hh
      have hz:z+1+i≠z:=by omega
      rw [setWire,if_neg hz] at h
      simpa [evalGates,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem evaluate_complete (gs : List Gate) (a : Nat→Bool) (m o : Nat) (ht:Topological 0 gs) :
    cnfVal (evalGates 0 gs a) (compile gs o m)=true ↔ evalGates 0 gs a o=true := by
  rw [compile_exact]
  have :=evaluation_gate_laws 0 gs a ht
  simp_all

-- Every satisfying assignment is a correct extension of its own input
-- coordinates; no auxiliary value is accepted merely because it is guessed.
theorem projection_unique (gs : List Gate) (a b : Nat→Bool) (ht:Topological 0 gs)
    (ha:∀ i (hi:i<gs.length),a i=gateValue a i gs[i])
    (hb:∀ i (hi:i<gs.length),b i=gateValue b i gs[i])
    (hin:∀ i (hi:i<gs.length),gs[i]=.input→a i=b i) :
    ∀ i<gs.length,a i=b i := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h:gs[i]=.input
    · exact hin i hi h
    · rw [ha i hi,hb i hi]
      apply gate_local_noninput _ _ _ _ h
      intro j hj
      have hj' :=ht i hi j hj
      simp at hj'
      exact ih j hj' (by omega)

#print axioms evaluation_preserves_earlier
#print axioms evaluation_gate_laws
#print axioms evaluation_keeps_input
#print axioms evaluate_complete
#print axioms projection_unique
#print axioms gate_exact
#print axioms blocks_exact
#print axioms compile_exact
#print axioms gate_local
#print axioms gate_local_noninput
#print axioms gate_lit_bound
#print axioms gate_size
#print axioms blocks_length
#print axioms blocks_clause_size
#print axioms compile_length
#print axioms compile_clause_size
#print axioms lit_token_length
#print axioms literal_non_delim
#print axioms clause_token_bound
#print axioms token_size
#print axioms bits_length
#print axioms physical_bound
#print axioms bitsOf_exact
#print axioms gate_count_physical
end NativeCircuit1129
