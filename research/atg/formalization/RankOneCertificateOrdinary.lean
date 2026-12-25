import RankOneModCertificate
import ProjectiveModRankOne
import StandardV0
import Mathlib.Algebra.Field.ZMod

/-! Actual bitstring certificate corresponds entry by entry to a normalized
symmetric rank-one second Veronese lift of the actual homogeneous quadrics.
This is more than existence of an abstract point. -/
namespace ATG.RankOneModCertificate
open ATG.TwoSorted ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings
open ATGPaperIIIModSyntax ATG.ProjectiveModPrefix
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem nv_std (k : Nat) : ATGPaperIIIV0Arith.nv stdCanonical k=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change stdCanonical.add (ATGPaperIIIV0Arith.nv stdCanonical k) stdCanonical.one=k+1
    rw [ih]
    rfl

def slot {q r : Nat} : Coord q r→Nat
  | none=>0
  | some (i,a)=>1+i.val*q+a.val

theorem slot_bound {q r : Nat} (a : Coord q r) : slot a≤(r+1)*q := by
  cases a with
  | none => simp [slot]
  | some v =>
    rcases v with ⟨i,j⟩
    have hi : i.val+1≤r+1 := i.isLt
    have hu := Nat.mul_le_mul_right q hi
    rw [Nat.add_mul,Nat.one_mul] at hu
    have hj := j.isLt
    simp only [slot]
    omega

theorem standard_rank_words (q r : Nat) (hq : 0<q) (X W : stdCanonical.Str)
    (h : Eval stdCanonical (fun _=>r) (fun j=>if j=0 then X else W) (rankSpec q)) :
    ∃ P : RankOnePoint (ZMod 2) q r (inputBits X.val r), P.W none none=1 ∧
      ∀ a b : Coord q r,
        rawBit (slot a*((r+1)*q+1)+slot b) W.val ↔ P.W a b=1 := by
  classical
  let n : NEnv stdCanonical := fun _=>r
  let s : SEnv stdCanonical := fun j=>if j=0 then X else W
  obtain ⟨Z,hl,hm,hrel⟩ := extractPrefix stdCanonical std_satisfies_V0 q n s
  have hpoint := (pointMod_iff stdCanonical std_satisfies_V0 q hq n X W Z hl hm hrel).mp h.1
  have hstd := (std_absoluteness (modFormula q) n (fun j=>if j=0 then X else Z)).mp hpoint
  have he : stdInclusion.sImage (fun j=>if j=0 then X else Z)=fun j=>if j=0 then X.val else Z.val := by
    funext j; by_cases hj:j=0 <;> simp [InitialEmbedding.sImage,stdInclusion,hj]
  rw [he] at hstd
  have hlocal : ModLocal q r X.val Z.val :=
    (modFormula_semantics q r X.val Z.val hq).mp hstd
  obtain ⟨R,hR⟩ := modLocal_prefix_exact hlocal
  let P : Point (ZMod 2) q r (inputBits X.val r) := ofPrefix R 1 one_ne_zero
  let Q : RankOnePoint (ZMod 2) q r (inputBits X.val r) := pointToRank P
  have hLayout := (layout_semantics q stdCanonical n s).mp h.2
  have firstRow (a : Coord q r) : rawBit (slot a) W.val ↔ pointCoord P a=1 := by
    cases a with
    | none => exact ⟨fun _=>rfl,fun _=>hLayout.2.2.1⟩
    | some z =>
      rcases z with ⟨i,j⟩
      have hi : i.val≤r := by have := i.isLt; omega
      have hj : j.val<q := j.isLt
      have hj' : ATGPaperIIIV0Arith.strict stdCanonical j.val (ATGPaperIIIV0Arith.nv stdCanonical q) := by
        rw [nv_std]
        exact Nat.lt_iff_le_and_ne.mp hj
      have hrel' := hrel i.val hi j.val hj'
      simp only [cpM,nv_std,ATGPaperIIIV0Arith.suc,s,n,if_neg Nat.one_ne_zero] at hrel'
      change rawBit (i.val*q+j.val) Z.val ↔ rawBit (i.val*q+j.val+1) W.val at hrel'
      have hrr := hR i j.val j.isLt
      change rawBit (i.val*q+j.val) Z.val ↔ (R.row i).val=j.val at hrr
      have hh : rawBit (slot (some (i,j))) W.val ↔ j=R.row i := by
        change rawBit (1+i.val*q+j.val) W.val ↔ j=R.row i
        rw [show 1+i.val*q+j.val=i.val*q+j.val+1 by omega,←hrel',hrr]
        exact ⟨fun h=> (Fin.ext h).symm,fun h=>congrArg Fin.val h.symm⟩
      rw [hh]
      change j=R.row i ↔ (if j=R.row i then (1:ZMod 2) else 0)=1
      by_cases h : j=R.row i <;> simp [h]
  refine ⟨Q,rfl,fun a b=>?_⟩
  have hb (c : Coord q r) : stdCanonical.le (slot c) (areaM stdCanonical q (n 0)) := by
    unfold areaM
    rw [nv_std]
    exact slot_bound c
  have hh := hLayout.2.2.2 (slot a) (hb a) (slot b) (hb b)
  simp only [idxM,dimM,areaM,nv_std,ATGPaperIIIV0Arith.suc,s,n,if_neg Nat.one_ne_zero] at hh
  change rawBit (slot a*((r+1)*q+1)+slot b) W.val ↔
    rawBit (slot a) W.val ∧ rawBit (slot b) W.val at hh
  rw [hh,firstRow,firstRow]
  change pointCoord P a=1 ∧ pointCoord P b=1 ↔ pointCoord P a*pointCoord P b=1
  have cases2 (z : ZMod 2) : z=0 ∨ z=1 := by
    have hv := ZMod.val_lt z
    have h : z.val=0 ∨ z.val=1 := by omega
    rcases h with h|h
    · left; rw [←ZMod.natCast_zmod_val z,h]; rfl
    · right; rw [←ZMod.natCast_zmod_val z,h]; rfl
  rcases cases2 (pointCoord P a) with hA|hA <;> rcases cases2 (pointCoord P b) with hB|hB <;> simp [hA,hB]

#print axioms nv_std
#print axioms slot_bound
#print axioms standard_rank_words
end
end ATG.RankOneModCertificate
