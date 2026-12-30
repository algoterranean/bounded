import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace ATG.Degree2638

/-- If each arithmetic term has hidden support at most b+D·charge,
the explicit coefficient valuation plus Boolean summation valuation
pays every target k with kD≤n-b (or the rounded-up target below). -/
theorem degree_charge (n b D t u k:Nat) (hD:0<D) (hu:u≤n)
    (hc:u≤b+D*t) (hk: k=0 ∨ (k-1)*D<n-b) : k≤t+(n-u) := by
  rcases hk with rfl|hk
  · omega
  have h1:n-b≤D*t+(n-u):=by omega
  have h2:D*t+(n-u)≤D*(t+(n-u)):=by
    rw [Nat.mul_add]
    have :=Nat.mul_le_mul_right (n-u) (show 1≤D by omega)
    simp at this
    omega
  by_contra! hn
  have hl:D*(t+(n-u))≤D*(k-1):=Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_comm (k-1) D] at hk
  omega

structure Piece (n:Nat) where
  c : Int
  s : Finset (Fin n)
  t : Nat

def val (a:Fin n→Bool) (S:Finset (Fin n)) : Int :=
  if ∀ i∈S,a i=true then 1 else 0

def evalP {n:Nat} (p:Piece n) (a:Fin n→Bool):Int:=p.c*val a p.s

def Good {n:Nat} (b D:Nat) (p:Piece n):Prop :=
  (2:Int)^p.t∣p.c ∧ p.s.card≤b+D*p.t

def mulP {n:Nat} (p q:Piece n):Piece n:=⟨p.c*q.c,p.s∪q.s,p.t+q.t⟩

theorem val_mul {n:Nat} (a:Fin n→Bool)(S T:Finset (Fin n)):
    val a (S∪T)=val a S*val a T:=by
  classical
  have h : (∀ i∈S∪T,a i=true)↔(∀ i∈S,a i=true)∧(∀ i∈T,a i=true):=by
    simp only [Finset.mem_union,or_imp,forall_and]
  unfold val
  by_cases hS:∀i∈S,a i=true <;> by_cases hT:∀i∈T,a i=true
  · have hU:=h.mpr ⟨hS,hT⟩
    simp only [if_pos hS,if_pos hT,if_pos hU,one_mul]
  · have hU:¬∀i∈S∪T,a i=true:=fun e=>hT (h.mp e).2
    simp only [if_pos hS,if_neg hT,if_neg hU,one_mul]
  · have hU:¬∀i∈S∪T,a i=true:=fun e=>hS (h.mp e).1
    simp only [if_neg hS,if_pos hT,if_neg hU,zero_mul]
  · have hU:¬∀i∈S∪T,a i=true:=fun e=>hS (h.mp e).1
    simp only [if_neg hS,if_neg hT,if_neg hU,zero_mul]

theorem mul_eval {n:Nat} (p q:Piece n)(a:Fin n→Bool):
    evalP (mulP p q) a=evalP p a*evalP q a:=by
  simp only [evalP,mulP,val_mul]
  ring

theorem good_mul {n b c D:Nat} (p q:Piece n) (hp:Good b D p) (hq:Good c D q):
    Good (b+c) D (mulP p q):=by
  constructor
  · unfold mulP
    simp only
    rw [pow_add]
    exact mul_dvd_mul hp.1 hq.1
  · change (p.s∪q.s).card≤b+c+D*(p.t+q.t)
    have h:=Finset.card_union_le p.s q.s
    have hpc:=hp.2
    have hqc:=hq.2
    rw [Nat.mul_add]
    omega

-- Odd-indicator expansion: XOR recurrence h↦h+m−2hm.
def odd {n:Nat}:List (Finset (Fin n))→List (Piece n)
  | []=>[]
  | S::L=>odd L ++ [⟨1,S,0⟩] ++
      (odd L).map (fun p=>⟨-2*p.c,p.s∪S,p.t+1⟩)

def evalL {n:Nat} (L:List (Piece n))(a:Fin n→Bool):Int :=
  (L.map fun p=>evalP p a).sum

def xorVal {n:Nat} (a:Fin n→Bool):List (Finset (Fin n))→Int
  | []=>0
  | S::L=>xorVal a L+val a S-2*xorVal a L*val a S

theorem evalL_append {n:Nat} (L M:List (Piece n))(a:Fin n→Bool):
    evalL (L++M) a=evalL L a+evalL M a:=by simp [evalL,List.sum_append]

theorem evalL_correction {n:Nat} (L:List (Piece n))(S:Finset (Fin n))(a:Fin n→Bool):
    evalL (L.map (fun p=>⟨-2*p.c,p.s∪S,p.t+1⟩)) a =
      -2*evalL L a*val a S:=by
  induction L with
  | nil=>simp [evalL]
  | cons p L ih=>
    simp only [List.map_cons,evalL,List.sum_cons] at *
    simp only [evalP,val_mul] at *
    rw [show (List.map (fun p=>p.c*val a p.s)
      (List.map (fun p=>({c:= -2*p.c,s:=p.s∪S,t:=p.t+1}:Piece n)) L)).sum =
      -2*(List.map (fun p=>p.c*val a p.s) L).sum*val a S from ih]
    ring

theorem odd_exact {n:Nat}(a:Fin n→Bool)(L:List (Finset (Fin n))):
    evalL (odd L) a=xorVal a L:=by
  induction L with
  | nil=>rfl
  | cons S L ih=>
    rw [odd,evalL_append,evalL_append,evalL_correction,ih,xorVal]
    simp [evalL,evalP]
    ring

theorem odd_good {n d:Nat}(L:List (Finset (Fin n)))
    (hd:∀S∈L,S.card≤d):∀p∈odd L,Good d d p:=by
  induction L with
  | nil=>simp [odd]
  | cons S L ih=>
    have hS:=hd S (by simp)
    have hL:=ih (fun T h=>hd T (by simp [h]))
    intro p hp
    simp only [odd,List.mem_append,List.mem_singleton,List.mem_map] at hp
    rcases hp with (hp|rfl)|⟨q,hq,rfl⟩
    · exact hL p hp
    · exact ⟨by simp [Good],by simpa [Good] using hS⟩
    · have h:=hL q hq
      constructor
      · simp only
        rw [pow_succ]
        obtain ⟨v,hv⟩:=h.1
        refine ⟨-v,?_⟩
        rw [hv]
        ring
      · change (q.s∪S).card≤d+d*(q.t+1)
        have hh:=Finset.card_union_le q.s S
        have hqc:=h.2
        rw [Nat.mul_succ]
        omega

def evenP {n:Nat}(L:List (Finset (Fin n))) : List (Piece n):=
  ⟨1,∅,0⟩::(odd L).map (fun p=>⟨-p.c,p.s,p.t⟩)

theorem even_good {n d D:Nat}(L:List (Finset (Fin n)))
    (hd:∀S∈L,S.card≤d)(hD:d≤D):∀p∈evenP L,Good d D p:=by
  intro p hp
  simp only [evenP,List.mem_cons,List.mem_map] at hp
  rcases hp with rfl|⟨q,hq,rfl⟩
  · constructor <;> simp
  · have h:=odd_good L hd q hq
    constructor
    · exact dvd_neg.mpr h.1
    · exact h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hD) _)

#print axioms degree_charge
#print axioms val_mul
#print axioms mul_eval
#print axioms good_mul
#print axioms odd_exact
#print axioms odd_good
#print axioms even_good
end ATG.Degree2638
