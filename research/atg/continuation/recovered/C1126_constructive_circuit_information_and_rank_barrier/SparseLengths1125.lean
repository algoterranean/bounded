import RobustWindow1121
namespace SparseLengths1125
open RobustWindow1121

-- Use only variable x_1; no growth of the variable universe except from 0 to 1.
def longTaut : Nat → Clause
  | 0 => taut
  | r+1 => longTaut r ++ [(1,true)]

theorem longTaut_true (a : Nat → Bool) (r : Nat) : clauseVal a (longTaut r)=true := by
  induction r with
  | zero => exact taut_true a
  | succ r ih =>
    change ((longTaut r ++ [(1,true)]).any (litVal a))=true
    rw [List.any_append]
    change (clauseVal a (longTaut r) || _)=true
    rw [ih]
    rfl

theorem longTaut_length (r : Nat) : (encodeClause (longTaut r)).length=24+9*r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [longTaut,encodeClause,List.flatMap_append,encodeLit] at *
    omega

def clauseCount (d : Nat) : Nat := if d%3=0 then 3 else if d%3=1 then 2 else 1
def duplicateCount (d : Nat) : Nat := (d-8*clauseCount d)/3

theorem exactTokenDecomposition (d : Nat) (hd : 22≤d) :
  1≤clauseCount d ∧ clauseCount d≤3 ∧ 8*clauseCount d+3*duplicateCount d=d := by
  unfold duplicateCount clauseCount
  by_cases h0 : d%3=0
  · simp [h0]; omega
  · by_cases h1 : d%3=1
    · simp [h0,h1]; omega
    · simp [h0,h1]; omega

def padTokens (f : CNF) (d : Nat) : CNF :=
 paddedCNF f (clauseCount d-1) ++ [longTaut (duplicateCount d)]

theorem padTokens_truth (a : Nat → Bool) (f : CNF) (d : Nat) :
 cnfVal a (padTokens f d)=cnfVal a f := by
  unfold padTokens
  change ((paddedCNF f (clauseCount d-1) ++ [longTaut (duplicateCount d)]).all (clauseVal a))=cnfVal a f
  rw [List.all_append]
  change (cnfVal a (paddedCNF f (clauseCount d-1)) && (clauseVal a (longTaut (duplicateCount d)) && true))=cnfVal a f
  rw [padding_preserves_truth,longTaut_true]
  simp

theorem padTokens_sat (f : CNF) (d : Nat) :
 (∃ a, cnfVal a (padTokens f d)=true) ↔ (∃ a, cnfVal a f=true) := by
  simp only [padTokens_truth]

theorem padTokens_length (f : CNF) (d : Nat) (hd : 22≤d) :
 (encodeCNF (padTokens f d)).length=(encodeCNF f).length+3*d := by
  have h := exactTokenDecomposition d hd
  have he : encodeCNF (padTokens f d) =
    encodeCNF (paddedCNF f (clauseCount d-1)) ++ encodeClause (longTaut (duplicateCount d)) := by
    simp [padTokens,encodeCNF,List.flatMap_append]
  rw [he,List.length_append,encode_padding,padding_length,longTaut_length]
  omega

theorem lit_multiple_three (l : Lit) : (encodeLit l).length % 3 = 0 := by
  obtain ⟨n,b⟩ := l
  cases b <;> simp [encodeLit,List.length_flatten,List.map_replicate] <;> omega

theorem flatMap_multiple_three {α : Type} (f : α→List Bool) (xs : List α)
 (h : ∀ x∈xs, (f x).length % 3=0) : (xs.flatMap f).length%3=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append]
    have hx := h x (by simp)
    have ht := ih (fun y hy=>h y (by simp [hy]))
    omega

theorem clause_multiple_three (c : Clause) : (encodeClause c).length%3=0 := by
  have h := flatMap_multiple_three encodeLit c (fun x _=>lit_multiple_three x)
  change ([false,false,false] ++ c.flatMap encodeLit ++ [false,false,true]).length%3=0
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem raw_multiple_three (f : CNF) : (encodeCNF f).length%3=0 :=
 flatMap_multiple_three encodeClause f (fun c _=>clause_multiple_three c)

def padExact (f : CNF) (L : Nat) : CNF :=
 padTokens f ((L-(encodeCNF f).length)/3)

theorem padExact_length (f : CNF) (L : Nat)
 (hL : (encodeCNF f).length+66≤L) (hdiv : L%3=0) :
 (encodeCNF (padExact f L)).length=L := by
  have hF := raw_multiple_three f
  have hd : 22≤(L-(encodeCNF f).length)/3 := by omega
  rw [padExact,padTokens_length _ _ hd]
  omega

theorem padExact_sat (f : CNF) (L : Nat) :
 (∃ a, cnfVal a (padExact f L)=true) ↔ (∃ a, cnfVal a f=true) :=
 padTokens_sat _ _

-- Finite exact-length correctness pulls back to all shorter valid instances.
theorem exact_length_pullback (solve : List Bool→Bool) (L : Nat)
 (hdiv : L%3=0)
 (hgood : ∀ f : CNF, (encodeCNF f).length=L →
   (solve (encodeCNF f)=true ↔ ∃ a,cnfVal a f=true))
 (f : CNF) (h : (encodeCNF f).length+66≤L) :
 solve (encodeCNF (padExact f L))=true ↔ ∃ a,cnfVal a f=true := by
  rw [hgood _ (padExact_length _ _ h hdiv),padExact_sat]

-- Every clause introduced by the padding only uses x_1.
theorem longTaut_var (r : Nat) (l : Lit) (hl : l∈longTaut r) : l.1=1 := by
  induction r with
  | zero => simp [longTaut,taut] at hl; rcases hl with rfl | rfl <;> rfl
  | succ r ih =>
    simp [longTaut] at hl
    rcases hl with h | rfl
    · exact ih h
    · rfl

-- Self-reduction by adding the unit clauses for a partial assignment.
def units (p : List Lit) : CNF := p.map (fun l=>[l])

theorem units_eval (a : Nat→Bool) (p : List Lit) :
 cnfVal a (units p)=p.all (litVal a) := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    change (clauseVal a [l] && cnfVal a (units p)) = (litVal a l && p.all (litVal a))
    rw [ih]
    simp [clauseVal]

theorem unit_extension (a : Nat→Bool) (f : CNF) (p : List Lit) :
 cnfVal a (f++units p)= (cnfVal a f && p.all (litVal a)) := by
  unfold cnfVal at *
  rw [List.all_append]
  change (f.all (clauseVal a) && cnfVal a (units p)) = _
  rw [units_eval]

theorem unit_split (f : CNF) (p : List Lit) (i : Nat)
 (h : ∃ a, cnfVal a (f++units p)=true) :
 (∃ a, cnfVal a (f++units (p++[(i,false)]))=true) ∨
 (∃ a, cnfVal a (f++units (p++[(i,true)]))=true) := by
  obtain ⟨a,ha⟩:=h
  have hh := (show cnfVal a f=true ∧ p.all (litVal a)=true by simpa [unit_extension,Bool.and_eq_true] using ha)
  cases hi : a i
  · left; exact ⟨a,by simp [unit_extension,List.all_append,litVal,hh.1,hh.2,hi]⟩
  · right; exact ⟨a,by simp [unit_extension,List.all_append,litVal,hh.1,hh.2,hi]⟩

def greedy (solve : CNF→Bool) (f : CNF) : List Nat → List Lit → List Lit
  | [], p=>p
  | i::is,p=>
    if solve (f++units (p++[(i,false)])) then
      greedy solve f is (p++[(i,false)])
    else greedy solve f is (p++[(i,true)])

theorem greedy_preserves (solve : CNF→Bool) (f : CNF)
 (hsolve : ∀ g : CNF, solve g=true ↔ ∃ a,cnfVal a g=true)
 (is : List Nat) (p : List Lit)
 (h : ∃ a, cnfVal a (f++units p)=true) :
 ∃ a, cnfVal a (f++units (greedy solve f is p))=true := by
  induction is generalizing p with
  | nil => exact h
  | cons i is ih =>
    unfold greedy
    split
    · rename_i hh
      exact ih _ ((hsolve _).mp hh)
    · rename_i hh
      rcases unit_split f p i h with hleft | hright
      · exact False.elim (hh ((hsolve _).mpr hleft))
      · exact ih _ hright

theorem unit_length (l : Lit) : (encodeClause [l]).length=3*(l.1+4) := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp [encodeClause,encodeLit,List.length_flatten,List.map_replicate] <;> omega

theorem units_length_bound (p : List Lit) (v : Nat)
 (h : ∀ l∈p,l.1≤v) : (encodeCNF (units p)).length≤p.length*(3*(v+4)) := by
  induction p with
  | nil => simp [units,encodeCNF]
  | cons l ls ih =>
    have hl := h l (by simp)
    have ht := ih (fun x hx=>h x (by simp [hx]))
    have he : encodeCNF (units (l::ls))=encodeClause [l]++encodeCNF (units ls) := rfl
    rw [he,List.length_append,unit_length,List.length_cons,Nat.add_mul,Nat.one_mul]
    have h1 : 3*(l.1+4)≤3*(v+4) := by omega
    omega

theorem unit_query_bound (f : CNF) (p : List Lit) (v B : Nat)
 (h : ∀ l∈p,l.1≤v) (hp : p.length≤B) :
 (encodeCNF (f++units p)).length ≤ (encodeCNF f).length+B*(3*(v+4)) := by
  have he : encodeCNF (f++units p)=encodeCNF f++encodeCNF (units p) := by simp [encodeCNF,List.flatMap_append]
  rw [he,List.length_append]
  exact Nat.add_le_add_left (Nat.le_trans (units_length_bound _ _ h) (Nat.mul_le_mul_right _ hp)) _

theorem greedy_local_preserves (solve : CNF→Bool) (f : CNF) (v B : Nat)
 (hsolve : ∀ p : List Lit, p.length≤B → (∀ l∈p,l.1≤v) →
    (solve (f++units p)=true ↔ ∃ a, cnfVal a (f++units p)=true))
 (is : List Nat) (p : List Lit)
 (hi : ∀ i∈is,i≤v) (hp : ∀ l∈p,l.1≤v)
 (hlen : p.length+is.length≤B)
 (h : ∃ a, cnfVal a (f++units p)=true) :
 ∃ a, cnfVal a (f++units (greedy solve f is p))=true := by
  induction is generalizing p with
  | nil => exact h
  | cons i is ih =>
    have hiv := hi i (by simp)
    have hit : ∀ x∈is,x≤v := fun x hx=>hi x (by simp [hx])
    have hlen' (b : Bool) : (p++[(i,b)]).length+is.length≤B := by
      simp at hlen ⊢; omega
    have hp' (b : Bool) : ∀ l∈p++[(i,b)],l.1≤v := by
      intro l hl
      simp at hl
      rcases hl with hmem | rfl
      · exact hp _ hmem
      · exact hiv
    have htest := hsolve (p++[(i,false)]) (by have := hlen' false; omega) (hp' false)
    unfold greedy
    split
    · rename_i hh
      exact ih _ hit (hp' _) (hlen' _) (htest.mp hh)
    · rename_i hh
      rcases unit_split f p i h with hleft | hright
      · exact False.elim (hh (htest.mpr hleft))
      · exact ih _ hit (hp' _) (hlen' _) hright

-- Output reconstruction: prefix literals are preserved, every requested
-- variable acquires a chosen polarity, and satisfying the units makes the
-- finite decoded assignment agree on all covered variables.
theorem greedy_prefix (solve : CNF→Bool) (f : CNF) (is : List Nat)
 (p : List Lit) (l : Lit) (hl : l∈p) : l∈greedy solve f is p := by
  induction is generalizing p with
  | nil => exact hl
  | cons i is ih =>
    unfold greedy
    split <;> apply ih <;> simp [hl]

theorem greedy_covers (solve : CNF→Bool) (f : CNF) (is : List Nat)
 (p : List Lit) (i : Nat) (hi : i∈is) :
 ∃ b, (i,b)∈greedy solve f is p := by
  induction is generalizing p with
  | nil => simp at hi
  | cons j js ih =>
    unfold greedy
    simp only [List.mem_cons] at hi
    split
    · rcases hi with rfl | ht
      · exact ⟨false,greedy_prefix _ _ _ _ _ (by simp)⟩
      · exact ih _ ht
    · rcases hi with rfl | ht
      · exact ⟨true,greedy_prefix _ _ _ _ _ (by simp)⟩
      · exact ih _ ht

def decodeAssignment (p : List Lit) (i : Nat) : Bool :=
 p.any (fun l=>l==(i,true))

theorem decode_agrees (a : Nat→Bool) (p : List Lit) (i : Nat)
 (hp : p.all (litVal a)=true) (hc : ∃ b,(i,b)∈p) :
 decodeAssignment p i=a i := by
  obtain ⟨b,hb⟩:=hc
  have hV := List.all_eq_true.mp hp
  have hbi : a i=b := by simpa [litVal] using hV (i,b) hb
  cases h : a i
  · have hn : (i,true)∉p := by
      intro ht
      have := hV (i,true) ht
      simp [litVal,h] at this
    simp [decodeAssignment]
    intro j hj he
    subst j
    exact hn hj
  · have he : b=true := hbi.symm.trans h
    subst b
    simp [decodeAssignment]
    simpa [h] using hb

theorem cnf_congr_on_vars (a b : Nat→Bool) (f : CNF)
 (h : ∀ c∈f, ∀ l∈c, a l.1=b l.1) :
 cnfVal a f=cnfVal b f := by
  induction f with
  | nil => rfl
  | cons c cs ih =>
    have hc : clauseVal a c=clauseVal b c := by
      have hlocal : ∀ l∈c, a l.1=b l.1 := fun l hl=>h c (by simp) l hl
      clear h ih
      induction c with
      | nil => rfl
      | cons l ls ih =>
        have he := hlocal l (by simp)
        have ht := ih (fun x hx=>hlocal x (by simp [hx]))
        change (litVal a l || clauseVal a ls)=(litVal b l || clauseVal b ls)
        rw [ht]
        simp [litVal,he]
    have ht := ih (fun c hc l hl=>h c (by simp [hc]) l hl)
    change (clauseVal a c && cnfVal a cs)=(clauseVal b c && cnfVal b cs)
    rw [hc,ht]

theorem decoded_greedy_correct (solve : CNF→Bool) (f : CNF) (is : List Nat)
 (cover : ∀ c∈f,∀ l∈c,l.1∈is)
 (hsolve : ∀ g : CNF, solve g=true ↔ ∃ a,cnfVal a g=true)
 (hsat : ∃ a,cnfVal a f=true) :
 cnfVal (decodeAssignment (greedy solve f is [])) f=true := by
  have hinit : ∃ a, cnfVal a (f++units [])=true := by simpa [units] using hsat
  obtain ⟨a,ha⟩:=greedy_preserves solve f hsolve is [] hinit
  have hh : cnfVal a f=true ∧ (greedy solve f is []).all (litVal a)=true := by
    simpa [unit_extension,Bool.and_eq_true] using ha
  rw [cnf_congr_on_vars _ a f]
  · exact hh.1
  · intro c hc l hl
    exact decode_agrees _ _ _ hh.2 (greedy_covers _ _ _ _ _ (cover c hc l hl))

theorem decoded_local_greedy_correct (solve : CNF→Bool) (f : CNF) (is : List Nat) (v : Nat)
 (cover : ∀ c∈f,∀ l∈c,l.1∈is) (hi : ∀ i∈is,i≤v)
 (hsolve : ∀ g : CNF, (encodeCNF g).length≤(encodeCNF f).length+is.length*(3*(v+4)) →
   (solve g=true ↔ ∃ a,cnfVal a g=true))
 (hsat : ∃ a,cnfVal a f=true) :
 cnfVal (decodeAssignment (greedy solve f is [])) f=true := by
  have hinit : ∃ a, cnfVal a (f++units [])=true := by simpa [units] using hsat
  have hlocal : ∀ p : List Lit,p.length≤is.length → (∀ l∈p,l.1≤v) →
    (solve (f++units p)=true ↔ ∃ a,cnfVal a (f++units p)=true) :=
    fun p hlen hv=>hsolve _ (unit_query_bound _ _ _ _ hv hlen)
  obtain ⟨a,ha⟩:=greedy_local_preserves solve f v is.length hlocal is [] hi (by simp) (by simp) hinit
  have hh : cnfVal a f=true ∧ (greedy solve f is []).all (litVal a)=true := by
    simpa [unit_extension,Bool.and_eq_true] using ha
  rw [cnf_congr_on_vars _ a f]
  · exact hh.1
  · intro c hc l hl
    exact decode_agrees _ _ _ hh.2 (greedy_covers _ _ _ _ _ (cover c hc l hl))

theorem exact_length_search (solve : List Bool→Bool) (L : Nat)
 (hdiv : L%3=0)
 (hgood : ∀ f : CNF, (encodeCNF f).length=L →
   (solve (encodeCNF f)=true ↔ ∃ a,cnfVal a f=true))
 (f : CNF) (is : List Nat) (v : Nat)
 (cover : ∀ c∈f,∀ l∈c,l.1∈is) (hi : ∀ i∈is,i≤v)
 (hL : (encodeCNF f).length+is.length*(3*(v+4))+66≤L)
 (hsat : ∃ a,cnfVal a f=true) :
 cnfVal (decodeAssignment (greedy (fun g=>solve (encodeCNF (padExact g L))) f is [])) f=true := by
  apply decoded_local_greedy_correct _ _ _ _ cover hi _ hsat
  intro g hg
  exact exact_length_pullback _ _ hdiv hgood _ (by omega)

-- Logarithmic hint budgets translate to polynomial enumeration work.
theorem logBudget_le (m r : Nat) (hm : 1≤m) :
 2^(r*m.log2)≤m^r := by
  rw [Nat.mul_comm r m.log2,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_eq_iff (by omega : m≠0) |>.mp rfl).1 r

theorem portfolio_work_bound (m r : Nat) (hm : 1≤m) :
 2^(r*m.log2+1) * 2^(r*m.log2) ≤ 2*m^(2*r) := by
  have h := logBudget_le m r hm
  rw [Nat.pow_succ,show 2*r=r*2 by omega,Nat.pow_mul m r 2]
  calc
    (2^(r*m.log2)*2)*2^(r*m.log2) = 2*(2^(r*m.log2)*2^(r*m.log2)) := by ac_rfl
    _ ≤ 2*(m^r*m^r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)
    _ = 2*(m^r)^2 := by rw [Nat.pow_two]

-- If one member of a portfolio generates a valid witness, verifying all
-- candidates removes the need to know which length was actually good.
theorem verified_portfolio {X W : Type} (V : X→W→Prop) (p : List (X→W))
 (x : X) (hgood : ∃ g∈p, V x (g x)) :
 ∃ w, w ∈ p.map (fun g=>g x) ∧ V x w := by
  obtain ⟨g,hg,hv⟩:=hgood
  exact ⟨g x,List.mem_map.mpr ⟨g,hg,rfl⟩,hv⟩

#print axioms longTaut_true
#print axioms longTaut_length
#print axioms exactTokenDecomposition
#print axioms padTokens_truth
#print axioms padTokens_sat
#print axioms padTokens_length
#print axioms lit_multiple_three
#print axioms flatMap_multiple_three
#print axioms clause_multiple_three
#print axioms raw_multiple_three
#print axioms padExact_length
#print axioms padExact_sat
#print axioms exact_length_pullback
#print axioms longTaut_var
#print axioms units_eval
#print axioms unit_extension
#print axioms unit_split
#print axioms greedy_preserves
#print axioms unit_length
#print axioms units_length_bound
#print axioms unit_query_bound
#print axioms greedy_local_preserves
#print axioms decoded_local_greedy_correct
#print axioms exact_length_search
#print axioms greedy_prefix
#print axioms greedy_covers
#print axioms decode_agrees
#print axioms cnf_congr_on_vars
#print axioms decoded_greedy_correct
#print axioms logBudget_le
#print axioms portfolio_work_bound
#print axioms verified_portfolio
end SparseLengths1125
