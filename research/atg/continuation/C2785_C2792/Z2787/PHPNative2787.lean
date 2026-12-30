import PaperII
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Simulation2787

namespace Z2787
open ATG.PaperII

def phpPos {m:Nat}(i:Fin (m+1))(j:Fin m):Literal:=⟨i.val*m+j.val,true⟩
def phpNeg {m:Nat}(i:Fin (m+1))(j:Fin m):Literal:=⟨i.val*m+j.val,false⟩
def phpPigeon {m:Nat}(i:Fin (m+1)):List Literal:=List.ofFn (phpPos i)
def phpCollision {m:Nat}(i k:Fin (m+1))(j:Fin m):List Literal:=[phpNeg i j,phpNeg k j]

def phpCNF (m:Nat):CNF:=
  List.ofFn (phpPigeon (m:=m)) ++
   ((List.ofFn fun i:Fin (m+1)=>
      ((List.ofFn fun k:Fin (m+1)=>
        if i.val<k.val then List.ofFn (phpCollision i k) else []).flatten)).flatten)

theorem pigeon_clause_mem {m:Nat}(i:Fin (m+1)) : phpPigeon i∈phpCNF m := by
  apply List.mem_append_left
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem collision_clause_mem {m:Nat}(i k:Fin (m+1))(j:Fin m)(hik:i.val<k.val):
    phpCollision i k j∈phpCNF m := by
  apply List.mem_append_right
  apply List.mem_flatten.mpr
  refine ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
  apply List.mem_flatten.mpr
  refine ⟨_,List.mem_ofFn.mpr ⟨k,rfl⟩,?_⟩
  rw [if_pos hik]
  exact List.mem_ofFn.mpr ⟨j,rfl⟩

theorem pos_true_iff {m:Nat}(a:Word)(i:Fin (m+1))(j:Fin m):
    litTrue a (phpPos i j)=true↔a[i.val*m+j.val]?=some true:=by
  unfold litTrue phpPos
  simp only
  cases h:a[i.val*m+j.val]? with
  | none=>simp
  | some b=>cases b <;> simp

theorem neg_false {m:Nat}(a:Word)(i:Fin (m+1))(j:Fin m)
    (h:litTrue a (phpPos i j)=true):litTrue a (phpNeg i j)=false:=by
  unfold litTrue phpNeg
  rw [(pos_true_iff a i j).mp h];rfl

theorem php_semantic_unsat (m:Nat)(a:Word):semanticVerify (phpCNF m) a=false:=by
  classical
  by_contra h
  have hz:semanticVerify (phpCNF m) a=true:=by cases h1:semanticVerify (phpCNF m) a <;> simp_all
  have hall:(phpCNF m).all (fun c=>c.any (litTrue a))=true:=
    by
      simp only [semanticVerify,Bool.and_eq_true] at hz
      exact hz.2
  have hchoose (i:Fin (m+1)):∃j:Fin m,litTrue a (phpPos i j)=true:=by
    have h1: (phpPigeon i).any (litTrue a)=true :=
      List.all_eq_true.mp hall _ (pigeon_clause_mem i)
    obtain ⟨l,hl,htrue⟩:=List.any_eq_true.mp h1
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hl
    exact ⟨j,htrue⟩
  let f:Fin (m+1)→Fin m:=fun i=>Classical.choose (hchoose i)
  have hf (i:Fin (m+1)):litTrue a (phpPos i (f i))=true:=Classical.choose_spec (hchoose i)
  have hd (i k:Fin (m+1))(hik:i.val<k.val):f i≠f k:=by
    intro he
    have h1:(phpCollision i k (f i)).any (litTrue a)=true:=
      List.all_eq_true.mp hall _ (collision_clause_mem i k (f i) hik)
    have h2:litTrue a (phpNeg i (f i))=false:=neg_false a i (f i) (hf i)
    have h3:litTrue a (phpNeg k (f i))=false:=by rw [he];exact neg_false a k (f k) (hf k)
    simp [phpCollision,h2,h3] at h1
  have hinj:Function.Injective f:=by
    intro i k hek
    rcases Nat.lt_trichotomy i.val k.val with hik|he|hki
    · exact False.elim (hd i k hik hek)
    · exact Fin.ext he
    · exact False.elim (hd k i hki hek.symm)
  have hc:=Fintype.card_le_of_injective f hinj
  simp at hc
  omega

theorem php_raw_unsat (m:Nat)(a:Word):RawParser.verify (encodeCNF (phpCNF m)) a=false:=by
  unfold RawParser.verify
  rw [RawParser.parse_complete]
  cases h:RawParser.stripMarker a <;> simp [h,php_semantic_unsat]

-- This legal family is not based on an abstract satisfiability proxy.
theorem php_raw_legal (m:Nat):RawParser.parse (encodeCNF (phpCNF m))=some (phpCNF m):=
  RawParser.parse_complete _

#print axioms pigeon_clause_mem
#print axioms collision_clause_mem
#print axioms php_semantic_unsat
#print axioms php_raw_unsat
#print axioms php_raw_legal
end Z2787

namespace Z2787
open ATG.PaperII
-- A proof-system extension with a completely literal structured receipt.
-- Flag false uses the old proof checker. Flag true uses a unary PHP
-- parameter, reconstructing the entire legal raw CNF.
def phpReceipt (w cert:Word):Bool :=
  cert.all id && (w == encodeCNF (phpCNF cert.length))

def plusProof (old:Word→Word→Bool)(w:Word)(z:Word):Bool :=
  match z with
  | [] => false
  | false::cert => old w cert
  | true::cert => phpReceipt w cert

theorem phpReceipt_sound (w cert:Word)(h:phpReceipt w cert=true):
    ∀ a,RawParser.verify w a=false:=by
  simp only [phpReceipt,Bool.and_eq_true,beq_iff_eq] at h
  intro a
  rw [h.2]
  exact php_raw_unsat cert.length a

theorem plusProof_sound (old:Word→Word→Bool)
    (hOld:∀ w z,old w z=true→∀a,RawParser.verify w a=false)
    (w z:Word)(h:plusProof old w z=true):∀a,RawParser.verify w a=false:=by
  cases z with
  | nil=>simp [plusProof] at h
  | cons b z=>cases b with
    | false=>exact hOld w z h
    | true=>exact phpReceipt_sound w z h

theorem oldProof_transport (old:Word→Word→Bool)(w z:Word):
    plusProof old w (false::z)=old w z:=rfl

theorem explicit_php_receipt (old:Word→Word→Bool)(m:Nat):
    plusProof old (encodeCNF (phpCNF m)) (true::List.replicate m true)=true:=by
  simp [plusProof,phpReceipt,List.all_replicate]

#print axioms phpReceipt_sound
#print axioms plusProof_sound
#print axioms oldProof_transport
#print axioms explicit_php_receipt
end Z2787
