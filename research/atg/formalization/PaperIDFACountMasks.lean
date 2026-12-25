import PaperIDFACountSegment

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBare
noncomputable section
set_option maxHeartbeats 3000000

def maskWidth (M : Model) (m : M.Num) : M.Num := M.mul (suc M m) m
def maskCap (M : Model) (m : M.Num) (byRow : Bool) : M.Num := if byRow then suc M m else m
def maskLength (M : Model) (m : M.Num) (byRow : Bool) : M.Num :=
  M.mul (suc M (maskCap M m byRow)) (maskWidth M m)

def maskCoord (M : Model) (byRow : Bool) (i r : M.Num) : M.Num := if byRow then i else r
def maskBitFormula (byRow : Bool) : Formula :=
  let a:=free 0
  let x:=free 1
  let m:=free 2
  (existsN m fun i=>existsN m fun r=>
    NativeFormula.and (lt r m) (NativeFormula.and (eq x (addr m i r))
      (NativeFormula.and (lt (if byRow then i else r) a) (atRow m i r 0)))) 0

theorem mask_bit_sem (M : Model) (m a x : M.Num) (Z : M.Str) (byRow : Bool) :
    Eval M (rectEnv a x (fun _=>m)) (fun _=>Z) (maskBitFormula byRow)↔
    ∃ i r,M.le i m∧strict M r m∧x=M.add (M.mul i m) r∧
      strict M (maskCoord M byRow i r) a∧row M m i r Z := by
  cases byRow <;> simp only [maskBitFormula,maskCoord,if_true,if_false,Bool.false_eq_true,
    existsN,free,NativeFormula.and,lt,le,eq,atRow,addr,bit,add,mul,rectEnv,Eval,evalTerm,push,row,strict] <;> grind

def MaskWord (M : Model) (m : M.Num) (byRow : Bool) (Z X : M.Str) : Prop :=
  M.le (M.length X) (maskLength M m byRow)∧
  ∀ a i r,M.le a (maskCap M m byRow)→M.le i m→strict M r m→
    (M.bit (M.add (M.mul a (maskWidth M m)) (M.add (M.mul i m) r)) X↔
      strict M (maskCoord M byRow i r) a∧row M m i r Z)

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem mask_word_exists (m : M.Num) (byRow : Bool) (Z : M.Str) : ∃ X,MaskWord M m byRow Z X := by
  obtain ⟨X,hLen,hRows⟩:=rect_emit F B S (suc M (maskCap M m byRow)) (maskWidth M m)
    (fun _=>m) (fun _=>Z) (maskBitFormula byRow)
  refine ⟨X,hLen,?_⟩
  intro a i r ha hi hr
  have hx:strict M (M.add (M.mul i m) r) (maskWidth M m) := rect_inside_general F B S _ _ _ _ hi hr
  have H:=hRows a _ ((F.B11 _ _).mp ha) hx
  rw [mask_bit_sem] at H
  change row M (maskWidth M m) a (M.add (M.mul i m) r) X↔_
  rw [H]
  constructor
  · rintro ⟨j,v,hj,hv,he,hLt,hZ⟩
    obtain ⟨h1,h2⟩:=rect_unique_general F B S _ _ _ _ _ hr hv he
    subst j;subst v;exact ⟨hLt,hZ⟩
  · rintro ⟨hLt,hZ⟩
    exact ⟨i,r,hi,hr,rfl,hLt,hZ⟩

theorem mask_coord_cover (m x : M.Num) (hm:strict M M.zero m)
    (hx:strict M x (maskWidth M m)) :
    ∃ i r,M.le i m∧strict M r m∧x=M.add (M.mul i m) r := by
  obtain ⟨i,r,hi,hr,he⟩:=rect_cover F B S (suc M m) m x hm hx
  exact ⟨i,r,(F.B11 _ _).mpr hi,hr,he⟩

theorem mask_zero {m : M.Num} {byRow : Bool} {Z X : M.Str} (hm:strict M M.zero m)
    (H:MaskWord M m byRow Z X) :
    ∀ x,strict M x (maskWidth M m)→¬M.bit x X := by
  intro x hx hX
  obtain ⟨i,r,hi,hr,he⟩:=mask_coord_cover F B S m x hm hx
  have hBit:= (H.2 M.zero i r (F.B9 _) hi hr).mp (by
    rw [zero_mul F B S,zero_add F B S,←he];exact hX)
  exact hBit.1.2 (F.B7 _ _ hBit.1.1 (F.B9 _))

theorem mask_full {m : M.Num} {Z X : M.Str} {byRow : Bool} (H:MaskWord M m byRow Z X)
    (i r : M.Num) (hi:M.le i m) (hr:strict M r m) :
    M.bit (M.add (M.mul (maskCap M m byRow) (maskWidth M m)) (M.add (M.mul i m) r)) X↔
      row M m i r Z := by
  rw [H.2 _ i r (le_refl F _) hi hr]
  have hLt:strict M (maskCoord M byRow i r) (maskCap M m byRow) := by
    cases byRow
    · exact hr
    · exact (F.B11 _ _).mp hi
  exact ⟨And.right,fun h=>⟨hLt,h⟩⟩

theorem row_unique_added {m a : M.Num} {Z : M.Str} (H:Injection M m Z)
    (ha:strict M a (suc M m)) :
    ∃ i r,M.le i m∧strict M r m∧i=a∧row M m i r Z∧
      ∀ j v,M.le j m→strict M v m→j=a→ row M m j v Z→j=i∧v=r := by
  obtain ⟨r,hr,hR,hU⟩:=H.1 a ((F.B11 _ _).mpr ha)
  exact ⟨a,r,(F.B11 _ _).mpr ha,hr,rfl,hR,fun j v _ hv hj hb=>⟨hj,hU v hv (hj ▸ hb)⟩⟩

theorem col_unique_added {m a : M.Num} {Z : M.Str} (H:Injection M m Z)
    (ha:strict M a m) :
    (∃ i r,M.le i m∧strict M r m∧r=a∧row M m i r Z∧
      ∀ j v,M.le j m→strict M v m→v=a→ row M m j v Z→j=i∧v=r)∨
    (∀ j v,M.le j m→strict M v m→v=a→¬row M m j v Z) := by
  classical
  by_cases he:∃ i,M.le i m∧row M m i a Z
  · obtain ⟨i,hi,hI⟩:=he
    refine Or.inl ⟨i,a,hi,ha,rfl,hI,?_⟩
    intro j v hj hv hv' hJ;subst v
    exact ⟨H.2 j i a hj hi ha hJ hI,rfl⟩
  · exact Or.inr (by intro j v hj hv he' hB;subst v;exact he ⟨j,hj,hB⟩)

theorem mask_delta_exists {m a i r : M.Num} {Z X : M.Str} {byRow : Bool}
    (hm:strict M M.zero m) (H:MaskWord M m byRow Z X) (ha:strict M a (maskCap M m byRow))
    (hi:M.le i m) (hr:strict M r m) (hc:maskCoord M byRow i r=a) (hZ:row M m i r Z)
    (hU:∀ j v,M.le j m→strict M v m→maskCoord M byRow j v=a→ row M m j v Z→j=i∧v=r) :
    ∀ x,strict M x (maskWidth M m)→
    (x=M.add (M.mul i m) r→
      (¬M.bit (M.add (M.mul a (maskWidth M m)) x) X∧
          M.bit (M.add (M.mul (suc M a) (maskWidth M m)) x) X))∧
    (x≠M.add (M.mul i m) r→
      (M.bit (M.add (M.mul a (maskWidth M m)) x) X↔
        M.bit (M.add (M.mul (suc M a) (maskWidth M m)) x) X)) := by
  intro x hx
  obtain ⟨j,v,hj,hv,he⟩:=mask_coord_cover F B S m x hm hx
  rw [he,H.2 a j v ha.1 hj hv,H.2 (suc M a) j v (suc_le_of_strict F _ _ ha) hj hv]
  constructor
  · intro hEq
    obtain ⟨h1,h2⟩:=rect_unique_general F B S _ _ _ _ _ hv hr hEq
    subst j;subst v
    rw [hc]
    exact ⟨fun h=>h.1.2 rfl,⟨(F.B11 _ _).mp (le_refl F _),hZ⟩⟩
  · intro hNe
    constructor
    · rintro ⟨hLt,hZ'⟩
      exact ⟨strict_le_trans F B S _ _ _ hLt (F.B8 _ _),hZ'⟩
    · rintro ⟨hLt,hZ'⟩
      have hLe:= (F.B11 _ _).mpr hLt
      have hNe' : maskCoord M byRow j v≠a := by
        intro hEq
        obtain ⟨he1,he2⟩:=hU j v hj hv hEq hZ'
        exact hNe (by rw [he1,he2])
      exact ⟨⟨hLe,hNe'⟩,hZ'⟩

theorem mask_delta_empty {m a : M.Num} {Z X : M.Str} {byRow : Bool}
    (hm:strict M M.zero m) (H:MaskWord M m byRow Z X) (ha:strict M a (maskCap M m byRow))
    (hNo:∀ j v,M.le j m→strict M v m→maskCoord M byRow j v=a→¬row M m j v Z) :
    ∀ x,strict M x (maskWidth M m)→
      (M.bit (M.add (M.mul a (maskWidth M m)) x) X↔
        M.bit (M.add (M.mul (suc M a) (maskWidth M m)) x) X) := by
  intro x hx
  obtain ⟨j,v,hj,hv,he⟩:=mask_coord_cover F B S m x hm hx
  rw [he,H.2 a j v ha.1 hj hv,H.2 (suc M a) j v (suc_le_of_strict F _ _ ha) hj hv]
  constructor
  · rintro ⟨hLt,hZ'⟩;exact ⟨strict_le_trans F B S _ _ _ hLt (F.B8 _ _),hZ'⟩
  · rintro ⟨hLt,hZ'⟩
    exact ⟨⟨(F.B11 _ _).mpr hLt,fun e=>hNo j v hj hv e hZ'⟩,hZ'⟩

#print axioms mask_bit_sem
#print axioms mask_word_exists
#print axioms mask_coord_cover
#print axioms mask_zero
#print axioms mask_full
#print axioms row_unique_added
#print axioms col_unique_added
#print axioms mask_delta_exists
#print axioms mask_delta_empty
end
end PaperI.RelDFA
