import PaperIHardStandardBound

/-! Standard finite perfect-heap address structure. Every copy in a
monotone formula occupies its own path, not a shared circuit gate. -/
namespace PaperI.MFV
open PaperI.Native
noncomputable section
set_option maxHeartbeats 1500000

def heapAddr (p : List Bool) : Nat := p.foldl (fun n b=>2*n+if b then 1 else 0) 1

theorem heapAddr_append (p : List Bool) (b : Bool) :
    heapAddr (p++[b])=2*heapAddr p+(if b then 1 else 0) := by simp [heapAddr,List.foldl_append]

theorem heapAddr_bounds (p : List Bool) : 2^p.length≤heapAddr p ∧ heapAddr p<2^(p.length+1) := by
  induction p using List.reverseRecOn with
  | nil=>decide
  | append_singleton p b ih=>
    rw [heapAddr_append]
    simp only [List.length_append,List.length_singleton,pow_succ] at *
    cases b <;> simp <;> omega

theorem heapAddr_exhaust (d v : Nat) (hv:2^d≤v) (hu:v<2^(d+1)) :
    ∃ p : List Bool,p.length=d∧heapAddr p=v := by
  induction d generalizing v with
  | zero=>exact ⟨[],rfl,by simp [heapAddr] at *;omega⟩
  | succ d ih=>
    simp only [pow_succ] at hv hu
    have h1:2^d≤v/2 := by omega
    have h2:v/2<2^(d+1) := by rw [pow_succ];omega
    obtain ⟨p,hp,he⟩:=ih (v/2) h1 h2
    let b:=decide (v%2=1)
    refine ⟨p++[b],by simp [hp],?_⟩
    rw [heapAddr_append,he]
    unfold b
    by_cases h:v%2=1 <;> simp [h] <;> omega

theorem heapAddr_injective_len (d : Nat) (p r : List Bool)
    (hp:p.length=d) (hr:r.length=d) (he:heapAddr p=heapAddr r) : p=r := by
  induction p using List.reverseRecOn generalizing d r with
  | nil=>cases r <;> simp_all <;> omega
  | append_singleton p b ih=>
    induction r using List.reverseRecOn with
    | nil=>simp at hp hr;omega
    | append_singleton r a _=>
      simp only [List.length_append,List.length_singleton] at hp hr
      rw [heapAddr_append,heapAddr_append] at he
      have hb:b=a := by cases b <;> cases a <;> simp_all <;> omega
      subst a
      have ha:heapAddr p=heapAddr r := by omega
      rw [ih p.length r rfl (by omega) ha]

/-- Tree indexed by exact remaining height. Leaves and labels are
Boolean; true gate label means AND, false means OR. -/
inductive Perfect : Nat→Type
  | leaf : Bool→Perfect 0
  | gate {h : Nat} : Bool→Perfect h→Perfect h→Perfect (h+1)

def treeValue : {h : Nat}→Perfect h→Bool
  | 0,.leaf b=>b
  | _+1,.gate b L R=>if b then treeValue L && treeValue R else treeValue L || treeValue R

def uniform : (h : Nat)→Bool→Perfect h
  | 0,b=>.leaf b
  | h+1,b=>.gate false (uniform h b) (uniform h b)

theorem uniform_value (h : Nat) (b : Bool) : treeValue (uniform h b)=b := by
  induction h with
  | zero=>rfl
  | succ h ih=>simp [uniform,treeValue,ih]

/-- Existential tree projection carries its actual remaining height;
no invalid depth can masquerade as a terminal leaf. -/
def descend : {h : Nat}→Perfect h→List Bool→Option (Sigma Perfect)
  | h,T,[]=>some ⟨h,T⟩
  | 0,.leaf _,_::_=>none
  | _+1,.gate _ L R,b::p=>if b then descend R p else descend L p

theorem descend_height {h : Nat} (T : Perfect h) (p : List Bool) (hp:p.length≤h) :
    ∃ U : Perfect (h-p.length), descend T p=some ⟨h-p.length,U⟩ := by
  induction p generalizing h with
  | nil=>simpa [descend] using (show ∃ U : Perfect h, descend T []=some ⟨h,U⟩ from ⟨T,by cases T <;> rfl⟩)
  | cons b p ih=>
    cases T with
    | leaf v=>simp at hp
    | @gate h k L R=>
      have h' : p.length≤h := by simp at hp;omega
      have he : h+1-(b::p).length=h-p.length := by simp
      rw [he]
      cases b
      · exact ih L h'
      · exact ih R h'

def nodeValue {h : Nat} (T : Perfect h) (p : List Bool) : Bool :=
  match descend T p with | some ⟨_,U⟩=>treeValue U | none=>false

def nodeLabel {h : Nat} (T : Perfect h) (p : List Bool) : Bool :=
  match descend T p with
  | some ⟨_,.gate b _ _⟩=>b
  | _=>false

theorem descend_append {h : Nat} (T : Perfect h) (p r : List Bool) :
    descend T (p++r)= (descend T p).bind (fun U=>descend U.2 r) := by
  induction p generalizing h with
  | nil=>cases T <;> rfl
  | cons b p ih=>
    cases T with
    | leaf v=>rfl
    | gate k L R=>cases b <;> simp [descend,ih]

#print axioms heapAddr_append
#print axioms heapAddr_bounds
#print axioms heapAddr_exhaust
#print axioms heapAddr_injective_len
#print axioms uniform_value
#print axioms descend_height
#print axioms descend_append
end
end PaperI.MFV
