import PaperIVBalancedGate1078
import PaperIVBalancedNormalize1078

/-! Literal fanout-unrestricted compare and mux gate rows. Every emitted
equation belongs to the typed three-variable gate source; application of
the deduplicated path compiler therefore has the simultaneous bounds. -/
namespace ATG.PaperIVBalanced1078
open PaperIVBalanced1077 SparsePLSPoint

structure CompareBlock (α : Type*) where
  a : α
  b : α
  notA : α
  eligible : α
  newLess : α
  xorLess : α
  andLess : α
  less : α
  xorAB : α
  eqAB : α
  equal : α

def compareBlockRows {α : Type*} (t oldLess oldEqual : α) (B : CompareBlock α) :
    List (GateEquation α) :=
  [.neg B.notA B.a t,
   .and B.eligible oldEqual B.notA,
   .and B.newLess B.eligible B.b,
   .xor B.xorLess oldLess B.newLess,
   .and B.andLess oldLess B.newLess,
   .xor B.less B.xorLess B.andLess,
   .xor B.xorAB B.a B.b,
   .neg B.eqAB B.xorAB t,
   .and B.equal oldEqual B.eqAB]

def satisfiesRows {α : Type*} (x : α→Bool) (rs : List (GateEquation α)) : Prop :=
  ∀ r∈rs,gateCondition x r

theorem compareBlockRows_length {α : Type*} (t l e : α) (B : CompareBlock α) :
    (compareBlockRows t l e B).length=9 := rfl

theorem xor_or {α : Type*} (x : α→Bool) (a b : α) :
    addF (addF (x a) (x b)) (mulF (x a) (x b))=(x a || x b) := by
  cases x a <;> cases x b <;> rfl

theorem xor_true (a : Bool) : addF a true = !a := by cases a <;> rfl

theorem compareBlockRows_exact {α : Type*} (x : α→Bool) (t l e : α)
    (B : CompareBlock α) (ht : x t=true)
    (h : satisfiesRows x (compareBlockRows t l e B)) :
    (x B.less,x B.equal)=compareStep (x B.a) (x B.b) (x l,x e) := by
  have h1:=h (.neg B.notA B.a t) (by simp [compareBlockRows])
  have h2:=h (.and B.eligible e B.notA) (by simp [compareBlockRows])
  have h3:=h (.and B.newLess B.eligible B.b) (by simp [compareBlockRows])
  have h4:=h (.xor B.xorLess l B.newLess) (by simp [compareBlockRows])
  have h5:=h (.and B.andLess l B.newLess) (by simp [compareBlockRows])
  have h6:=h (.xor B.less B.xorLess B.andLess) (by simp [compareBlockRows])
  have h7:=h (.xor B.xorAB B.a B.b) (by simp [compareBlockRows])
  have h8:=h (.neg B.eqAB B.xorAB t) (by simp [compareBlockRows])
  have h9:=h (.and B.equal e B.eqAB) (by simp [compareBlockRows])
  simp only [gateCondition] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h6,h4,h5,xor_or,h3,h2,h1,ht,xor_true,h9,h8,h7,ht,xor_true]
  rfl

structure MuxBlock (α : Type*) where
  select : α
  a : α
  b : α
  notSelect : α
  left : α
  right : α
  out : α

def muxBlockRows {α : Type*} (t : α) (B : MuxBlock α) : List (GateEquation α) :=
  [.neg B.notSelect B.select t,
   .and B.left B.select B.a,
   .and B.right B.notSelect B.b,
   .xor B.out B.left B.right]

theorem muxBlockRows_length {α : Type*} (t : α) (B : MuxBlock α) :
    (muxBlockRows t B).length=4 := rfl

theorem muxBlockRows_exact {α : Type*} (x : α→Bool) (t : α) (B : MuxBlock α)
    (ht : x t=true) (h : satisfiesRows x (muxBlockRows t B)) :
    x B.out=mux (x B.select) (x B.a) (x B.b) := by
  have h1:=h (.neg B.notSelect B.select t) (by simp [muxBlockRows])
  have h2:=h (.and B.left B.select B.a) (by simp [muxBlockRows])
  have h3:=h (.and B.right B.notSelect B.b) (by simp [muxBlockRows])
  have h4:=h (.xor B.out B.left B.right) (by simp [muxBlockRows])
  simp only [gateCondition] at h1 h2 h3 h4
  rw [h4,h2,h3,h1,ht,xor_true]
  cases x B.select <;> cases x B.a <;> cases x B.b <;> rfl

def compareOut {α : Type*} (init : α×α) : List (CompareBlock α)→α×α
  | []=>init
  | B::_=>(B.less,B.equal)

def compareRows {α : Type*} (t : α) (init : α×α) : List (CompareBlock α)→List (GateEquation α)
  | []=>[.zero init.1,.one init.2 t]
  | B::bs=> let old:=compareOut init bs
            compareRows t init bs ++ compareBlockRows t old.1 old.2 B

theorem compareRows_length {α : Type*} (t : α) (init : α×α)
    (bs : List (CompareBlock α)) : (compareRows t init bs).length=2+9*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [compareRows,List.length_append,compareBlockRows_length,List.length_cons,ih]
    omega

theorem compareRows_exact {α : Type*} (x : α→Bool) (t : α) (init : α×α)
    (bs : List (CompareBlock α)) (ht : x t=true) (hs : satisfiesRows x (compareRows t init bs)) :
    (x (compareOut init bs).1,x (compareOut init bs).2)=
      compareWord (bs.map (fun b=>x b.a)) (bs.map (fun b=>x b.b)) := by
  induction bs with
  | nil =>
    have hl:=hs (.zero init.1) (by simp [compareRows])
    have he:=hs (.one init.2 t) (by simp [compareRows])
    change x init.1=false at hl
    change x init.2=x t at he
    rw [ht] at he
    simp [compareOut,compareWord,hl,he]
  | cons b bs ih =>
    have htail : satisfiesRows x (compareRows t init bs) := by
      intro r hr
      exact hs r (List.mem_append_left _ hr)
    have hblock : satisfiesRows x (compareBlockRows t (compareOut init bs).1 (compareOut init bs).2 b) := by
      intro r hr
      exact hs r (List.mem_append_right _ hr)
    have hp:=compareBlockRows_exact x t (compareOut init bs).1 (compareOut init bs).2 b ht hblock
    rw [ih htail] at hp
    exact hp

theorem compareRows_unsigned {α : Type*} (x : α→Bool) (t : α) (init : α×α)
    (bs : List (CompareBlock α)) (ht : x t=true) (hs : satisfiesRows x (compareRows t init bs)) :
    x (compareOut init bs).1 =
      decide (unsignedValue (bs.map (fun b=>x b.a)) < unsignedValue (bs.map (fun b=>x b.b))) := by
  have h:=compareRows_exact x t init bs ht hs
  rw [compare_exact _ _ (by simp)] at h
  exact congrArg Prod.fst h

end ATG.PaperIVBalanced1078
