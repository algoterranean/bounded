import SparseLengths1125
import LocalPolynomial1127
namespace LocalPadding1127
open RobustWindow1121 SparseLengths1125 LocalPolynomial1127

def slot (b : Bool) : Clause := if b then [(1,false),(1,true)] else taut

theorem slot_truth (a : Nat→Bool) (b : Bool) : clauseVal a (slot b)=true := by
  cases b <;> cases h : a 1 <;> simp [slot,taut,clauseVal,litVal,h]

theorem slot_length (b : Bool) : (encodeClause (slot b)).length=24 := by
  cases b <;> rfl

theorem slots_distinct : encodeClause (slot false)≠encodeClause (slot true) := by decide

def paddingCube (f : CNF) (bs : List Bool) : CNF := f++bs.map slot

theorem cube_truth (a : Nat→Bool) (f : CNF) (bs : List Bool) :
 cnfVal a (paddingCube f bs)=cnfVal a f := by
  unfold paddingCube cnfVal
  rw [List.all_append]
  have h : (bs.map slot).all (clauseVal a)=true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp hc
    exact slot_truth _ _
  simp [h]

theorem slot_list_length (bs : List Bool) :
 (encodeCNF (bs.map slot)).length=24*bs.length := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>
    change (encodeClause (slot b)++encodeCNF (bs.map slot)).length=_
    rw [List.length_append,slot_length,ih,List.length_cons,Nat.mul_succ]
    omega

theorem cube_length (f : CNF) (bs : List Bool) :
 (encodeCNF (paddingCube f bs)).length=(encodeCNF f).length+24*bs.length := by
  have he : encodeCNF (paddingCube f bs)=encodeCNF f++encodeCNF (bs.map slot) := by
    simp [paddingCube,encodeCNF,List.flatMap_append]
  rw [he,List.length_append,slot_list_length]

def vecList : {n : Nat}→Vec n→List Bool
 | _,.nil=>[]
 | _,.cons b bs=>b::vecList bs

theorem vecList_length {n} (x : Vec n) : (vecList x).length=n := by
  induction x with
  | nil=>rfl
  | cons b xs ih=>simp [vecList,ih]

def exactCube {n : Nat} (f : CNF) (x : Vec n) (L : Nat) : CNF :=
 padExact (paddingCube f (vecList x)) L

theorem exactCube_truth {n} (a : Nat→Bool) (f : CNF) (x : Vec n) (L : Nat) :
 cnfVal a (exactCube f x L)=cnfVal a f := by
  unfold exactCube padExact
  rw [padTokens_truth,cube_truth]

theorem exactCube_length {n} (f : CNF) (x : Vec n) (L : Nat)
 (hL : (encodeCNF f).length+24*n+66≤L) (hdiv : L%3=0) :
 (encodeCNF (exactCube f x L)).length=L := by
  unfold exactCube
  apply padExact_length _ _ _ hdiv
  rw [cube_length,vecList_length]
  exact hL

def readAssignment (w : List Bool) (i : Nat) : Bool := w.getD (i-1) false

theorem trim_agrees (w : List Bool) (v i : Nat) (hi : 0<i) (hib : i≤v) :
 readAssignment (w.take v) i=readAssignment w i := by
  unfold readAssignment
  simp [List.getD_eq_getElem?_getD,List.getElem?_take,show i-1<v by omega]

-- CNF semantic congruence on used variables (no index 0 in raw syntax).
theorem cnf_used_congr (f : CNF) (a b : Nat→Bool)
 (h : ∀ c∈f,∀ l∈c,a l.1=b l.1) : cnfVal a f=cnfVal b f := by
  induction f with
  | nil=>rfl
  | cons c cs ih=>
    have hc : clauseVal a c=clauseVal b c := by
      have hlocal : ∀ l∈c,a l.1=b l.1 := fun l hl=>h c (by simp) l hl
      clear h ih
      induction c with
      | nil=>rfl
      | cons l ls ih=>
        have he:=hlocal l (by simp)
        have ht:=ih (fun x hx=>hlocal x (by simp [hx]))
        change (litVal a l || clauseVal a ls)=(litVal b l || clauseVal b ls)
        rw [ht]
        simp [litVal,he]
    have ht:=ih (fun cl hcl l hl=>h cl (by simp [hcl]) l hl)
    change (clauseVal a c && cnfVal a cs)=(clauseVal b c && cnfVal b cs)
    rw [hc,ht]

theorem projected_witness {n} (f : CNF) (x : Vec n) (L v : Nat) (w : List Bool)
 (hvars : ∀ c∈f,∀ l∈c,0<l.1 ∧ l.1≤v)
 (hlen : v≤w.length)
 (h : cnfVal (readAssignment w) (exactCube f x L)=true) :
 (w.take v).length=v ∧ cnfVal (readAssignment (w.take v)) f=true := by
  have ht := cnf_used_congr f (readAssignment (w.take v)) (readAssignment w)
    (fun c hc l hl=>trim_agrees w v l.1 (hvars c hc l hl).1 (hvars c hc l hl).2)
  refine ⟨by simp [List.length_take,hlen],?_⟩
  rw [ht,←exactCube_truth _ f x L]
  exact h

-- The actual verifier is permitted to be stronger than this check, e.g.
-- also require the precise padded maximum variable-name length.
def success {n} (S : CNF→List Bool) (f : CNF) (L v : Nat) (x : Vec n) : Bool :=
 let F:=exactCube f x L
 let w:=S F
 decide (v≤w.length) && cnfVal (readAssignment w) F

theorem success_projects {n} (S : CNF→List Bool) (f : CNF) (L v : Nat) (x : Vec n)
 (hvars : ∀ c∈f,∀ l∈c,0<l.1 ∧ l.1≤v)
 (h : success S f L v x=true) :
 ((S (exactCube f x L)).take v).length=v ∧
 cnfVal (readAssignment ((S (exactCube f x L)).take v)) f=true := by
  have h' : v≤(S (exactCube f x L)).length ∧
    cnfVal (readAssignment (S (exactCube f x L))) (exactCube f x L)=true := by
    simpa [success,Bool.and_eq_true] using h
  exact projected_witness _ _ _ _ _ hvars h'.1 h'.2

theorem unsat_rejects {n} (S : CNF→List Bool) (f : CNF) (L v : Nat) (x : Vec n)
 (h : ¬∃ a,cnfVal a f=true) : success S f L v x=false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  have hh : cnfVal (readAssignment (S (exactCube f x L))) (exactCube f x L)=true := by
    simpa [success,Bool.and_eq_true] using (Bool.and_eq_true_iff.mp htrue).2
  apply h
  exact ⟨_,by simpa [exactCube_truth] using hh⟩

-- The algebraic certificate is used only to prove one verifying padding
-- exists in the deterministic candidate list. It is never evaluated.
theorem recovered_witness {n} (S : CNF→List Bool) (f : CNF) (L v d : Nat)
 (p : Poly n) (cs bad : List (Vec n)) (hl : Low p d)
 (hn : ∃ x,eval p x=true)
 (hsep : cs.Pairwise (fun a b=>2*d<distance a b))
 (hcount : bad.length<cs.length)
 (herr : ∀ x,eval p x=true→success S f L v x=false→x∈bad)
 (hvars : ∀ c∈f,∀ l∈c,0<l.1 ∧ l.1≤v) :
 ∃ c∈cs,∃ x,distance x c≤d ∧
  ((S (exactCube f x L)).take v).length=v ∧
  cnfVal (readAssignment ((S (exactCube f x L)).take v)) f=true := by
  obtain ⟨c,hc,x,hd,hx⟩:=one_sided_robust_hit p d (success S f L v) cs bad hl hn hsep hcount herr
  exact ⟨c,hc,x,hd,success_projects _ _ _ _ _ hvars hx⟩

theorem subcube_recovered_witness {n} (S : CNF→List Bool) (f : CNF) (L v d b : Nat)
 (p : Poly n) (bad : List (Vec n)) (hl : Low p d) (hn : ∃ x,eval p x=true)
 (hk : d+b≤n) (hcount : bad.length<2^b)
 (herr : ∀ x,eval p x=true→success S f L v x=false→x∈bad)
 (hvars : ∀ c∈f,∀ l∈c,0<l.1 ∧ l.1≤v) :
 ∃ s : Pick n (d+b),∃ y,
  ((S (exactCube f (embed s y) L)).take v).length=v ∧
  cnfVal (readAssignment ((S (exactCube f (embed s y) L)).take v)) f=true := by
  obtain ⟨s,y,h⟩:=robust_origin_subcube p (success S f L v) d b bad hl hn hk hcount herr
  exact ⟨s,y,success_projects _ _ _ _ _ hvars h⟩

#print axioms slot_truth
#print axioms slot_length
#print axioms slots_distinct
#print axioms cube_truth
#print axioms slot_list_length
#print axioms cube_length
#print axioms vecList_length
#print axioms exactCube_truth
#print axioms exactCube_length
#print axioms trim_agrees
#print axioms cnf_used_congr
#print axioms projected_witness
#print axioms success_projects
#print axioms unsat_rejects
#print axioms recovered_witness
#print axioms subcube_recovered_witness
end LocalPadding1127
