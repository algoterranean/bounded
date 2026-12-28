import SparseLengths1125
namespace CircuitInformation1126
open RobustWindow1121 SparseLengths1125

-- Flat acyclic Boolean gates refer to input wires or strictly earlier gates.
inductive Gate where
 | constant : Bool → Gate
 | neg : Nat → Gate
 | conj : Nat → Nat → Gate
 | disj : Nat → Nat → Gate
 | xor : Nat → Nat → Gate
 deriving DecidableEq, Repr

def validGate (n : Nat) : Gate→Bool
 | .constant _ => true
 | .neg i => decide (i<n)
 | .conj i j | .disj i j | .xor i j => decide (i<n ∧ j<n)

def evalGate (w : List Bool) : Gate→Bool
 | .constant b => b
 | .neg i => !(w.getD i false)
 | .conj i j => w.getD i false && w.getD j false
 | .disj i j => w.getD i false || w.getD j false
 | .xor i j => w.getD i false != w.getD j false

def checkGates : Nat→List Gate→Bool
 | _,[] => true
 | n,g::gs => validGate n g && checkGates (n+1) gs

def extendWires : List Bool→List Gate→List Bool
 | w,[] => w
 | w,g::gs => extendWires (w++[evalGate w g]) gs

theorem extend_length (w : List Bool) (gs : List Gate) :
 (extendWires w gs).length=w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp [extendWires]
  | cons g gs ih => simp [extendWires,ih]; omega

theorem extend_prefix (w : List Bool) (gs : List Gate) :
 (extendWires w gs).take w.length=w := by
  induction gs generalizing w with
  | nil => simp [extendWires]
  | cons g gs ih =>
    have h := ih (w++[evalGate w g])
    have ht : (extendWires (w++[evalGate w g]) gs).take w.length=
      ((extendWires (w++[evalGate w g]) gs).take (w++[evalGate w g]).length).take w.length := by
      simp [List.take_take]
    rw [extendWires,ht,h]
    simp

structure Circuit where
 inputs : Nat
 gates : List Gate
 output : Nat
 deriving DecidableEq, Repr

def validCircuit (c : Circuit) : Bool :=
 checkGates c.inputs c.gates && decide (c.output<c.inputs+c.gates.length)

def evalCircuit (c : Circuit) (x : List Bool) : Option Bool :=
 if validCircuit c && decide (x.length=c.inputs) then
   some ((extendWires x c.gates).getD c.output false)
 else none

theorem eval_success_iff (c : Circuit) (x : List Bool) :
 (∃ b, evalCircuit c x=some b) ↔ validCircuit c=true ∧ x.length=c.inputs := by
  unfold evalCircuit
  split <;> simp_all

theorem output_in_range (c : Circuit) (x : List Bool) (b : Bool)
 (h : evalCircuit c x=some b) :
 c.output < (extendWires x c.gates).length := by
  obtain ⟨hv,hlen⟩ := (eval_success_iff c x).mp ⟨b,h⟩
  have hb : c.output<c.inputs+c.gates.length := by
    simpa [validCircuit,Bool.and_eq_true] using (show decide (c.output<c.inputs+c.gates.length)=true from (Bool.and_eq_true_iff.mp hv).2)
  rw [extend_length,hlen]
  exact hb

-- A small gate record parser. Any missing, negative (unrepresentable here),
-- malformed, forward, or out-of-range wire reference fails checking.
def gateRecord : Gate→List Nat
 | .constant false => [0,0]
 | .constant true => [0,1]
 | .neg i => [1,i]
 | .conj i j => [2,i,j]
 | .disj i j => [3,i,j]
 | .xor i j => [4,i,j]

def parseGate : List Nat→Option Gate
 | [0,0] => some (.constant false)
 | [0,1] => some (.constant true)
 | [1,i] => some (.neg i)
 | [2,i,j] => some (.conj i j)
 | [3,i,j] => some (.disj i j)
 | [4,i,j] => some (.xor i j)
 | _ => none

theorem gate_record_roundtrip (g : Gate) : parseGate (gateRecord g)=some g := by
  cases g with
  | constant b => cases b <;> rfl
  | neg i => rfl
  | conj i j => rfl
  | disj i j => rfl
  | xor i j => rfl

def parseGates : List (List Nat)→Option (List Gate)
 | [] => some []
 | x::xs => do
   let g←parseGate x
   let gs←parseGates xs
   pure (g::gs)

theorem gates_roundtrip (gs : List Gate) : parseGates (gs.map gateRecord)=some gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [parseGates,gate_record_roundtrip,ih]

def parseCircuit (n out : Nat) (rs : List (List Nat)) : Option Circuit := do
 let gs←parseGates rs
 let c:=Circuit.mk n gs out
 if validCircuit c then some c else none

theorem circuit_parse (c : Circuit) (hc : validCircuit c=true) :
 parseCircuit c.inputs c.output (c.gates.map gateRecord)=some c := by
  cases c <;> simp [parseCircuit,gates_roundtrip,hc]

def solveCircuit (c : Circuit) (x : List Bool) : Bool :=
 (evalCircuit c x).getD false

def witnessVia (f : CNF) (is : List Nat) (L : Nat) (c : Circuit) : Nat→Bool :=
 decodeAssignment (greedy (fun g=>solveCircuit c (encodeCNF (padExact g L))) f is [])

def circuitPortfolio (f : CNF) (is : List Nat) (L : Nat) (cs : List Circuit) : Bool :=
 cs.any (fun c=> cnfVal (witnessVia f is L c) f)

theorem portfolio_sound (f : CNF) (is : List Nat) (L : Nat) (cs : List Circuit)
 (h : circuitPortfolio f is L cs=true) : ∃ a,cnfVal a f=true := by
  obtain ⟨c,_,hc⟩:=List.any_eq_true.mp h
  exact ⟨witnessVia f is L c,hc⟩

theorem portfolio_complete (f : CNF) (is : List Nat) (v L : Nat) (cs : List Circuit)
 (hdiv : L%3=0) (cover : ∀ c∈f,∀ l∈c,l.1∈is) (hi : ∀ i∈is,i≤v)
 (hL : (encodeCNF f).length+is.length*(3*(v+4))+66≤L)
 (hgood : ∃ C∈cs,∀ g : CNF, (encodeCNF g).length=L →
   (solveCircuit C (encodeCNF g)=true ↔ ∃ a,cnfVal a g=true))
 (hsat : ∃ a,cnfVal a f=true) : circuitPortfolio f is L cs=true := by
  obtain ⟨C,hmem,hC⟩:=hgood
  apply List.any_eq_true.mpr
  exact ⟨C,hmem,exact_length_search (solveCircuit C) L hdiv hC f is v cover hi hL hsat⟩

-- Exact encoded SAT contains equality as a restriction across two halves.
def wordUnits {n : Nat} (u : Fin n→Bool) : CNF :=
 List.ofFn (fun i : Fin n=> [(i.val+1,u i)])

theorem wordUnits_truth {n : Nat} (a : Nat→Bool) (u : Fin n→Bool) :
 cnfVal a (wordUnits u)=true ↔ ∀ i : Fin n, a (i.val+1)=u i := by
  unfold cnfVal wordUnits
  simp [List.all_eq_true,List.mem_ofFn,clauseVal,litVal]

def wordRead {n : Nat} (u : Fin n→Bool) (j : Nat) : Bool :=
 if h : j-1<n then u ⟨j-1,h⟩ else false

theorem word_read_exact {n : Nat} (u : Fin n→Bool) (i : Fin n) :
 wordRead u (i.val+1)=u i := by
  unfold wordRead
  simp [i.isLt]

theorem equality_cnf {n : Nat} (u v : Fin n→Bool) :
 (∃ a,cnfVal a (wordUnits u++wordUnits v)=true) ↔ u=v := by
  constructor
  · rintro ⟨a,ha⟩
    have hab : cnfVal a (wordUnits u)=true ∧ cnfVal a (wordUnits v)=true := by
      simpa [cnfVal,List.all_append,Bool.and_eq_true] using ha
    have hu := (wordUnits_truth a u).mp hab.1
    have hv := (wordUnits_truth a v).mp hab.2
    funext i
    exact (hu i).symm.trans (hv i)
  · rintro rfl
    have h := (wordUnits_truth (wordRead u) u).mpr (word_read_exact u)
    exact ⟨wordRead u,by simp [cnfVal,List.all_append] at h ⊢; exact h⟩

theorem word_units_same_length {n : Nat} (u v : Fin n→Bool) :
 (encodeCNF (wordUnits u)).length=(encodeCNF (wordUnits v)).length := by
  unfold encodeCNF wordUnits
  rw [List.length_flatMap,List.length_flatMap]
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_map,List.getElem_ofFn,unit_length]

theorem word_units_length_le {n : Nat} (u : Fin n→Bool) :
 (encodeCNF (wordUnits u)).length≤n*(3*(n+4)) := by
  let p:=List.ofFn (fun i : Fin n=>(i.val+1,u i))
  have he : wordUnits u=units p := by
    unfold wordUnits units p
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem_map,List.getElem_ofFn]
  rw [he]
  have ht := units_length_bound p n (by
    intro l hl
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hl
    omega)
  simpa [p] using ht

theorem equality_raw_concat_length {n : Nat} (u v : Fin n→Bool) :
 (encodeCNF (wordUnits u++wordUnits v)).length≤2*n*(3*(n+4)) := by
  have he : encodeCNF (wordUnits u++wordUnits v)=encodeCNF (wordUnits u)++encodeCNF (wordUnits v) := by
    simp [encodeCNF,List.flatMap_append]
  rw [he,List.length_append]
  have hu:=word_units_length_le u
  have hv:=word_units_length_le v
  rw [Nat.mul_comm 2 n,Nat.mul_assoc,Nat.mul_comm 2 (3*(n+4)),←Nat.mul_assoc]
  omega

-- Stronger restriction: encode a mask on all 2^v assignments.
-- Exactly one extra sign-controlled literal turns an exclusion clause
-- into a tautology, keeping length and all other variable indices fixed.
def allAssignments : (n : Nat) → List (Fin n→Bool)
 | 0 => [Fin.elim0]
 | n+1 => (allAssignments n).flatMap
     (fun z=>[Fin.cases false z,Fin.cases true z])

theorem assignment_mem (n : Nat) (z : Fin n→Bool) : z∈allAssignments n := by
  induction n with
  | zero =>
    have h : z=Fin.elim0 := by funext i; exact Fin.elim0 i
    simp [allAssignments,h]
  | succ n ih =>
    let tail : Fin n→Bool := fun i=>z i.succ
    have ht := ih tail
    have he : Fin.cases (z 0) tail=z := by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · rfl
      · rfl
    rw [allAssignments,List.mem_flatMap]
    refine ⟨tail,ht,?_⟩
    cases h : z 0 <;> simp_all

theorem assignments_length (n : Nat) : (allAssignments n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allAssignments,List.length_flatMap,Nat.pow_succ]
    have h : (List.map (fun _ : Fin n→Bool=>2) (allAssignments n)).sum =
        (allAssignments n).length*2 := by
      induction allAssignments n with
      | nil => rfl
      | cons x xs ih => simp [ih]; omega
    simpa only [List.length_cons,List.length_nil, h, ih]

def exclude {v : Nat} (z : Fin v→Bool) : Clause :=
 List.ofFn (fun i : Fin v=>(i.val+1,!z i))

def toggle {n : Nat} (z : Fin (n+1)→Bool) (on : Bool) : Clause :=
 exclude z ++ [(1,if on then z 0 else !z 0)]

def restrictWord {v : Nat} (a : Nat→Bool) : Fin v→Bool := fun i=>a (i.val+1)

theorem exclude_false {v : Nat} (a : Nat→Bool) (z : Fin v→Bool) :
 clauseVal a (exclude z)=false ↔ restrictWord a=z := by
  constructor
  · intro h
    funext i
    have hn : litVal a (i.val+1,!z i)=false := by
      have hm : (i.val+1,!z i)∈exclude z := by
        unfold exclude
        exact List.mem_ofFn.mpr ⟨i,rfl⟩
      by_cases ht : litVal a (i.val+1,!z i)=true
      · have htrue : clauseVal a (exclude z)=true := List.any_eq_true.mpr ⟨_,hm,ht⟩
        rw [h] at htrue
        contradiction
      · exact Bool.eq_false_iff.mpr ht
    change a (i.val+1)=z i
    cases hz : z i <;> cases ha : a (i.val+1) <;> simp_all [litVal]
  · intro h
    by_cases ht : clauseVal a (exclude z)=true
    · obtain ⟨l,hl,hv⟩:=List.any_eq_true.mp ht
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hl
      have he := congrFun h i
      change a (i.val+1)=z i at he
      cases hz : z i <;> simp [litVal,he,hz] at hv
    · exact Bool.eq_false_iff.mpr ht

theorem toggle_correct {n : Nat} (a : Nat→Bool) (z : Fin (n+1)→Bool) (on : Bool) :
 clauseVal a (toggle z on)=true ↔ on=true ∨ restrictWord a≠z := by
  have hbase := exclude_false a z
  unfold toggle
  change ((exclude z ++ [(1,if on then z 0 else !z 0)]).any (litVal a))=true ↔ _
  rw [List.any_append]
  change (clauseVal a (exclude z) || (litVal a (1,if on then z 0 else !z 0) || false))=true ↔ _
  by_cases he : restrictWord a=z
  · have h0 := hbase.mpr he
    have ha : a 1=z 0 := congrFun he 0
    cases on <;> cases hz : z 0 <;> simp [he,h0,litVal,ha,hz]
  · have h1 : clauseVal a (exclude z)=true := by
      cases hh : clauseVal a (exclude z)
      · exact False.elim (he (hbase.mp hh))
      · rfl
    simp [h1,he]

def maskCNF {n : Nat} (mask : (Fin (n+1)→Bool)→Bool) : CNF :=
 (allAssignments (n+1)).map (fun z=>toggle z (mask z))

theorem mask_truth {n : Nat} (a : Nat→Bool) (mask : (Fin (n+1)→Bool)→Bool) :
 cnfVal a (maskCNF mask)=true ↔ mask (restrictWord a)=true := by
  constructor
  · intro h
    have ht := List.all_eq_true.mp h (toggle (restrictWord a) (mask (restrictWord a)))
      (List.mem_map.mpr ⟨restrictWord a,assignment_mem _ _,rfl⟩)
    simpa [toggle_correct] using ht
  · intro h
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp hc
    apply (toggle_correct _ _ _).mpr
    by_cases he : restrictWord a=z
    · left; simpa [←he] using h
    · exact Or.inr he

theorem restrict_read {v : Nat} (z : Fin v→Bool) : restrictWord (wordRead z)=z := by
  funext i
  exact word_read_exact _ _

theorem mask_intersection_sat {n : Nat} (u v : (Fin (n+1)→Bool)→Bool) :
 (∃ a,cnfVal a (maskCNF u++maskCNF v)=true) ↔
 ∃ z,u z=true ∧ v z=true := by
  constructor
  · rintro ⟨a,ha⟩
    have hh : cnfVal a (maskCNF u)=true ∧ cnfVal a (maskCNF v)=true := by
      simpa [cnfVal,List.all_append,Bool.and_eq_true] using ha
    exact ⟨restrictWord a,(mask_truth _ _).mp hh.1,(mask_truth _ _).mp hh.2⟩
  · rintro ⟨z,hu,hv⟩
    have hlu := (mask_truth (wordRead z) u).mpr (by simpa [restrict_read] using hu)
    have hlv := (mask_truth (wordRead z) v).mpr (by simpa [restrict_read] using hv)
    exact ⟨wordRead z,by simpa [cnfVal,List.all_append,Bool.and_eq_true] using And.intro hlu hlv⟩

theorem lit_length_exact (l : Lit) : (encodeLit l).length=3*(l.1+2) := by
  obtain ⟨i,b⟩:=l
  cases b <;> simp [encodeLit,List.length_flatten,List.map_replicate] <;> omega

theorem toggle_length_same {n : Nat} (z w : Fin (n+1)→Bool) (b c : Bool) :
 (encodeClause (toggle z b)).length=(encodeClause (toggle w c)).length := by
  simp only [encodeClause,List.length_append,List.length_cons,List.length_nil,toggle,
    List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have h : ((exclude z).flatMap encodeLit).length=((exclude w).flatMap encodeLit).length := by
    unfold exclude
    rw [List.length_flatMap,List.length_flatMap]
    apply congrArg List.sum
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_map,List.getElem_ofFn,List.getElem_ofFn,lit_length_exact,lit_length_exact]
  rw [h,lit_length_exact,lit_length_exact]

theorem mask_length_same {n : Nat} (u v : (Fin (n+1)→Bool)→Bool) :
 (encodeCNF (maskCNF u)).length=(encodeCNF (maskCNF v)).length := by
  unfold encodeCNF maskCNF
  rw [List.length_flatMap,List.length_flatMap,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  exact toggle_length_same z z _ _

theorem flat_length_le {α : Type} (f : α→List Bool) (xs : List α) (B : Nat)
 (h : ∀ x∈xs,(f x).length≤B) : (xs.flatMap f).length≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy=>h y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem toggle_length_le {n : Nat} (z : Fin (n+1)→Bool) (b : Bool) :
 (encodeClause (toggle z b)).length≤6+(n+2)*(3*(n+3)) := by
  have hl : (toggle z b).length=n+2 := by simp [toggle,exclude]
  have h : ∀ l∈toggle z b,(encodeLit l).length≤3*(n+3) := by
    intro l hl
    have hvar : l.1≤n+1 := by
      simp only [toggle,List.mem_append,List.mem_singleton] at hl
      rcases hl with hl | rfl
      · unfold exclude at hl
        obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hl
        omega
      · simp
    rw [lit_length_exact]
    omega
  have ht := flat_length_le encodeLit (toggle z b) (3*(n+3)) h
  rw [hl] at ht
  change ([false,false,false]++(toggle z b).flatMap encodeLit++[false,false,true]).length≤_
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem mask_length_le {n : Nat} (u : (Fin (n+1)→Bool)→Bool) :
 (encodeCNF (maskCNF u)).length≤2^(n+1)*(6+(n+2)*(3*(n+3))) := by
  have hm : (maskCNF u).length=2^(n+1) := by simp [maskCNF,assignments_length]
  have h : ∀ c∈maskCNF u,(encodeClause c).length≤6+(n+2)*(3*(n+3)) := by
    intro c hc
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp hc
    exact toggle_length_le _ _
  have ht := flat_length_le encodeClause (maskCNF u) (6+(n+2)*(3*(n+3))) h
  rw [hm] at ht
  exact ht

-- Any rectangular support cover of the equality matrix cannot use the
-- same rectangle for distinct diagonal points (Boolean rank obstruction).
theorem equality_rectangles_injective {α β : Type}
 (rows cols : β→α→Prop) (h : ∀ u v : α, (∃ t, rows t u ∧ cols t v) ↔ u=v)
 (pick : α→β) (hp : ∀ u,rows (pick u) u ∧ cols (pick u) u)
 (u v : α) (he : pick u=pick v) : u=v := by
  apply (h u v).mp
  refine ⟨pick u,(hp u).1,?_⟩
  rw [he]
  exact (hp v).2

-- Rank factorization of an identity matrix would give a left inverse
-- and hence an injective compression, regardless of coefficient field.
theorem left_inverse_injective {α β : Type} (compress : α→β) (expand : β→α)
 (h : ∀ x,expand (compress x)=x) :
 ∀ x y,compress x=compress y→x=y := by
  intro x y he
  rw [←h x,←h y,he]

#print axioms extend_length
#print axioms extend_prefix
#print axioms eval_success_iff
#print axioms output_in_range
#print axioms gate_record_roundtrip
#print axioms gates_roundtrip
#print axioms circuit_parse
#print axioms portfolio_sound
#print axioms portfolio_complete
#print axioms wordUnits_truth
#print axioms word_read_exact
#print axioms equality_cnf
#print axioms word_units_same_length
#print axioms word_units_length_le
#print axioms equality_raw_concat_length
#print axioms assignment_mem
#print axioms assignments_length
#print axioms exclude_false
#print axioms toggle_correct
#print axioms mask_truth
#print axioms restrict_read
#print axioms mask_intersection_sat
#print axioms lit_length_exact
#print axioms toggle_length_same
#print axioms mask_length_same
#print axioms flat_length_le
#print axioms toggle_length_le
#print axioms mask_length_le
#print axioms equality_rectangles_injective
#print axioms left_inverse_injective
end CircuitInformation1126
