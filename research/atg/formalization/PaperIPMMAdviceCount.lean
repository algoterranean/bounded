import PaperIPMMDecodeIteration
import Mathlib.Data.List.OfFn

/-! Exact finite recording of retained-layer advice. A set of at most b
marked entries in a universe A is encoded by b ordered optional slots
(padding with none), so its count is ≤(|A|+1)^b. This deliberately loose
constant-factor budget suffices for the manuscript's fixed r,s and k
logarithmic in width; it does not expand a small-gate truth table. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable {α : Type} [Fintype α] [DecidableEq α]

def BoundedSets (α : Type) (b : Nat) := {S : Finset α // S.card≤b}
instance (b : Nat) : Fintype (BoundedSets α b) := by unfold BoundedSets;infer_instance

def setSlots (b : Nat) (S : BoundedSets α b) : Fin b→Option α := fun i=>S.val.toList[i.val]?

theorem setSlots_injective (b : Nat) : Function.Injective (@setSlots α b) := by
  intro S R h
  apply Subtype.ext
  ext x
  constructor <;> intro hx
  · have hx' : x∈S.val.toList := by simpa using hx
    obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx'
    have hi' : i<b := by simpa using hi.trans_le (show S.val.toList.length≤b by simpa using S.property)
    have hh:=congrFun h ⟨i,hi'⟩
    change S.val.toList[i]?=R.val.toList[i]? at hh
    rw [List.getElem?_eq_getElem hi,he] at hh
    have hm := List.mem_iff_getElem?.mpr ⟨i,hh.symm⟩
    simpa using hm
  · have hx' : x∈R.val.toList := by simpa using hx
    obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx'
    have hi' : i<b := hi.trans_le (by simpa using R.property)
    have hh:=congrFun h ⟨i,hi'⟩
    change S.val.toList[i]?=R.val.toList[i]? at hh
    rw [List.getElem?_eq_getElem hi,he] at hh
    have hm := List.mem_iff_getElem?.mpr ⟨i,hh⟩
    simpa using hm

theorem boundedSets_count (b : Nat) : Fintype.card (BoundedSets α b)≤(Fintype.card α+1)^b := by
  have h:=Fintype.card_le_of_injective (@setSlots α b) (setSlots_injective b)
  simpa [Fintype.card_fun,Fintype.card_option,Nat.add_comm] using h

variable {J r k s : Nat}

def BudgetScript (J r k s : Nat) := {a : Fin s→Message J r k // (∑ i,(a i).keep.card)≤r*s}
instance : Fintype (BudgetScript J r k s) := by unfold BudgetScript;infer_instance

def maskSet (a : BudgetScript J r k s) : Finset (Fin s × Fin k) :=
  Finset.univ.filter fun x=>x.2∈(a.val x.1).keep

theorem maskSet_card (a : BudgetScript J r k s) : (maskSet a).card=∑ i,(a.val i).keep.card := by
  let u:Finset (Σ _ : Fin s,Fin k):=Finset.univ.sigma fun i=>(a.val i).keep
  have he : maskSet a=u.map (Equiv.sigmaEquivProd (Fin s) (Fin k)).toEmbedding := by
    ext x
    simp [maskSet,u,Finset.mem_sigma,Finset.mem_map]
  simp [he,u,Finset.card_sigma]

def scriptCode (a : BudgetScript J r k s) : (Fin s→Fin J×Fin r) × BoundedSets (Fin s×Fin k) (r*s) :=
  ⟨fun i=>((a.val i).child,(a.val i).pos),⟨maskSet a,by rw [maskSet_card];exact a.property⟩⟩

theorem scriptCode_injective : Function.Injective (@scriptCode J r k s) := by
  intro a b he
  apply Subtype.ext
  funext i
  have h1:=congrFun (congrArg Prod.fst he) i
  have h2:=congrArg (fun x=>(x.2.val : Finset (Fin s×Fin k))) he
  have hk : (a.val i).keep=(b.val i).keep := by
    ext j
    have hh : (i,j)∈maskSet a↔(i,j)∈maskSet b := by rw [show maskSet a=maskSet b from h2]
    simpa [maskSet] using hh
  have hc : (a.val i).child=(b.val i).child := congrArg Prod.fst h1
  have hp : (a.val i).pos=(b.val i).pos := congrArg Prod.snd h1
  cases hA : a.val i
  cases hB : b.val i
  rw [hA,hB] at hc hp hk
  simp only at hc hp hk
  cases hc;cases hp;cases hk;rfl

theorem budgetScript_count : Fintype.card (BudgetScript J r k s)≤(J*r)^s*(s*k+1)^(r*s) := by
  have h := Fintype.card_le_of_injective (@scriptCode J r k s) scriptCode_injective
  have h' := boundedSets_count (α:=Fin s×Fin k) (r*s)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at h h'
  exact h.trans (Nat.mul_le_mul_left _ h')

theorem ofFn_message_mass (a : Fin s→Message J r k) : messageMass (List.ofFn a)=∑ i,(a i).keep.card := by
  simp [messageMass,List.map_ofFn,List.sum_ofFn]

theorem list_to_budget (ms : List (Message J r k)) (h:ms.length=s) (hm:messageMass ms≤r*s) :
    ∃ a : BudgetScript J r k s,List.ofFn a.val=ms := by
  subst s
  let f : Fin ms.length→Message J r k := fun i=>ms[i]
  have he : List.ofFn f=ms := List.ofFn_getElem _
  refine ⟨⟨f,?_⟩,he⟩
  rw [←ofFn_message_mass,he];exact hm

#print axioms setSlots_injective
#print axioms boundedSets_count
#print axioms maskSet_card
#print axioms scriptCode_injective
#print axioms budgetScript_count
#print axioms ofFn_message_mass
#print axioms list_to_budget
end
end PaperI.PMM
