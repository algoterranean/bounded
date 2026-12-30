import DegreeBudget
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
open scoped BigOperators
namespace ATG.Degree2638

noncomputable section
variable {n:Nat}

def cubeEquiv (S:Finset (Fin n)):
    {a:Fin n→Bool // ∀i∈S,a i=true} ≃ ({i:Fin n // i∉S}→Bool) where
  toFun := fun a i=>a.val i.val
  invFun := fun f=>⟨fun i=>if h:i∈S then true else f ⟨i,h⟩,fun i hi=>by simp [hi]⟩
  left_inv := by
    intro a
    apply Subtype.ext
    funext i
    by_cases h:i∈S
    · simp [h,a.property i h]
    · simp [h]
  right_inv := by
    intro f
    funext i
    simp [i.property]

theorem val_cube (S:Finset (Fin n)):
    (∑ a:Fin n→Bool,val a S)=(2:Int)^(n-S.card):=by
  classical
  unfold val
  rw [Finset.sum_boole]
  have h0 : Fintype.card {a:Fin n→Bool // ∀i∈S,a i=true} = 2^(n-S.card) := by
    rw [Fintype.card_congr (cubeEquiv S),Fintype.card_fun,Fintype.card_bool,
      Fintype.card_subtype_compl]
    simp [Fintype.card_coe]
  -- card of the filtered universe is the cardinal of its subtype.
  have hcard := Fintype.card_of_subtype
    (p:=fun a:Fin n→Bool=>∀i∈S,a i=true)
    (Finset.univ.filter (fun a:Fin n→Bool=>∀i∈S,a i=true)) (by intro a; simp)
  rw [←hcard]
  exact_mod_cast h0

theorem piece_cube (p:Piece n):
    (∑ a:Fin n→Bool,evalP p a)=p.c*(2:Int)^(n-p.s.card):=by
  unfold evalP
  rw [←Finset.mul_sum,val_cube]

theorem piece_divisible {p:Piece n}{b D k:Nat} (hD:0<D)
    (hg:Good b D p) (hk:k=0 ∨ (k-1)*D<n-b):
    (2:Int)^k ∣ ∑ a:Fin n→Bool,evalP p a:=by
  rw [piece_cube]
  have ht:=degree_charge n b D p.t p.s.card k hD
    (by simpa using Finset.card_le_univ p.s) hg.2 hk
  have hdiv : (2:Int)^(p.t+(n-p.s.card))∣p.c*(2:Int)^(n-p.s.card):=by
    rw [pow_add]
    exact mul_dvd_mul hg.1 (dvd_refl _)
  exact (pow_dvd_pow _ ht).trans hdiv


theorem expansion_divisible (L:List (Piece n)){b D k:Nat} (hD:0<D)
    (hg:∀p∈L,Good b D p) (hk:k=0 ∨ (k-1)*D<n-b):
    (2:Int)^k ∣ ∑ a:Fin n→Bool,evalL L a:=by
  induction L with
  | nil=>simp [evalL]
  | cons p L ih=>
    change (2:Int)^k ∣ ∑ a:Fin n→Bool,(evalP p a+evalL L a)
    rw [Finset.sum_add_distrib]
    exact dvd_add (piece_divisible hD (hg p (by simp)) hk)
      (ih (fun q hq=>hg q (by simp [hq])))

def mulL (L M:List (Piece n)):List (Piece n):=
  L.flatMap fun p=>M.map (mulP p)

theorem map_mul_eval (p:Piece n)(M:List (Piece n))(a:Fin n→Bool):
    evalL (M.map (mulP p)) a=evalP p a*evalL M a:=by
  induction M with
  | nil=>simp [evalL]
  | cons q M ih=>
    change evalP (mulP p q) a+evalL (M.map (mulP p)) a =
      evalP p a*(evalP q a+evalL M a)
    rw [mul_eval,ih,mul_add]

theorem mulL_eval (L M:List (Piece n))(a:Fin n→Bool):
    evalL (mulL L M) a=evalL L a*evalL M a:=by
  induction L with
  | nil=>simp [mulL,evalL]
  | cons p L ih=>
    rw [mulL,List.flatMap_cons,evalL_append,map_mul_eval]
    change evalP p a*evalL M a+evalL (mulL L M) a =
      (evalP p a+evalL L a)*evalL M a
    rw [ih,add_mul]

theorem mulL_good {b c D:Nat}(L M:List (Piece n))
    (hL:∀p∈L,Good b D p)(hM:∀q∈M,Good c D q):
    ∀v∈mulL L M,Good (b+c) D v:=by
  intro v hv
  simp only [mulL,List.mem_flatMap,List.mem_map] at hv
  obtain ⟨p,hp,q,hq,rfl⟩:=hv
  exact good_mul p q (hL p hp) (hM q hq)

theorem even_eval (L:List (Finset (Fin n)))(a:Fin n→Bool):
    evalL (evenP L) a=1-xorVal a L:=by
  have h:=odd_exact a L
  unfold evenP
  change evalP ⟨1,∅,0⟩ a + evalL ((odd L).map (fun p=>⟨-p.c,p.s,p.t⟩)) a=_
  have hn(M:List (Piece n)):evalL (M.map (fun p=>⟨-p.c,p.s,p.t⟩)) a = -evalL M a:=by
    induction M with
    | nil=>simp [evalL]
    | cons p M ih=>
      change evalP ⟨-p.c,p.s,p.t⟩ a+evalL (M.map (fun p=>⟨-p.c,p.s,p.t⟩)) a = -(evalP p a+evalL M a)
      rw [ih]
      simp only [evalP,neg_mul,neg_add] <;> ring
  rw [hn,h]
  simp [evalP,val]
  ring

def systemP : List (List (Finset (Fin n))) → List (Piece n)
  | []=>[⟨1,∅,0⟩]
  | E::Es=>mulL (evenP E) (systemP Es)

def systemValue (a:Fin n→Bool):List (List (Finset (Fin n)))→Int
  | []=>1
  | E::Es=>(1-xorVal a E)*systemValue a Es

theorem system_eval (E:List (List (Finset (Fin n))))(a:Fin n→Bool):
    evalL (systemP E) a=systemValue a E:=by
  induction E with
  | nil=>simp [systemP,systemValue,evalL,evalP,val]
  | cons E Es ih=>rw [systemP,mulL_eval,even_eval,ih,systemValue]

def deg (E:List (Finset (Fin n))):Nat:=(E.map Finset.card).foldl max 0
-- Give literal explicit degree list as certificate; no semantic degree
-- computation is presumed. d_i upper-bounds every monomial in equation i.
inductive PaidDegrees (D:Nat) : List (List (Finset (Fin n)))→Nat→Prop
  | nil : PaidDegrees D [] 0
  | cons {E Es d b} :
      (∀S∈E,S.card≤d)→d≤D→PaidDegrees D Es b→PaidDegrees D (E::Es) (d+b)

theorem system_good {D b:Nat}{E:List (List (Finset (Fin n)))}(h:PaidDegrees D E b):
    ∀p∈systemP E,Good b D p:=by
  induction h with
  | nil=>
    intro p hp
    simp only [systemP,List.mem_singleton] at hp
    subst p
    constructor <;> simp
  | @cons E Es d b hd hD h ih=>
    exact mulL_good _ _ (even_good E hd hD) ih

theorem actual_boolean_system_divisible {E:List (List (Finset (Fin n)))}{D b k:Nat}
    (hD:0<D)(h:PaidDegrees D E b)(hk:k=0 ∨ (k-1)*D<n-b):
    (2:Int)^k∣∑ a:Fin n→Bool,systemValue a E:=by
  have hh:=expansion_divisible (systemP E) hD (system_good h) hk
  simpa [system_eval] using hh


def xorBit (a:Fin n→Bool):List (Finset (Fin n))→Bool
  | []=>false
  | S::L=> decide (∀i∈S,a i=true) != xorBit a L

theorem xor_bit_exact (a:Fin n→Bool)(L:List (Finset (Fin n))):
    xorVal a L = if xorBit a L then 1 else 0:=by
  induction L with
  | nil=>rfl
  | cons S L ih=>
    rw [xorVal,ih]
    change (if xorBit a L then (1:Int) else 0)+val a S-
      2*(if xorBit a L then (1:Int) else 0)*val a S =
      if decide (∀i∈S,a i=true) != xorBit a L then 1 else 0
    unfold val
    by_cases h:(∀i∈S,a i=true)
    · have hd : decide (∀i∈S,a i=true)=true := decide_eq_true h
      rw [if_pos h,hd]
      cases he:xorBit a L <;> decide
    · have hd : decide (∀i∈S,a i=true)=false := decide_eq_false h
      rw [if_neg h,hd]
      cases he:xorBit a L <;> decide

theorem system_indicator (a:Fin n→Bool)(E:List (List (Finset (Fin n)))):
    systemValue a E = if ∀ f∈E,xorBit a f=false then 1 else 0:=by
  induction E with
  | nil=>simp [systemValue]
  | cons f E ih=>
    rw [systemValue,xor_bit_exact,ih]
    by_cases h:∀g∈E,xorBit a g=false <;> cases hf:xorBit a f <;> simp [hf,h]

theorem actual_fiber_count_divisible {E:List (List (Finset (Fin n)))}{D b k:Nat}
    (hD:0<D)(h:PaidDegrees D E b)(hk:k=0 ∨ (k-1)*D<n-b):
    (2:Int)^k∣ ((Finset.univ.filter (fun a:Fin n→Bool=>∀f∈E,xorBit a f=false)).card:Int):=by
  have hh:=actual_boolean_system_divisible hD h hk
  simp only [system_indicator,Finset.sum_boole] at hh
  exact hh

#print axioms xor_bit_exact
#print axioms system_indicator
#print axioms actual_fiber_count_divisible
#print axioms val_cube
#print axioms piece_cube
#print axioms piece_divisible
#print axioms expansion_divisible
#print axioms system_eval
#print axioms system_good
#print axioms actual_boolean_system_divisible
end
end ATG.Degree2638
