import PaperIMFVNamedForward
import PaperIMFVWalkFormula

/-! The exact partial-path evaluation is determined by the completed
three-level blocks, then at most two remaining OR/AND path digits.
Unlike full recursive evaluation this reads just supplied prefix rows. -/
namespace PaperI.MFV
open PaperI.Native
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000

theorem residueRead_completed (q : Nat) (Z : Bits) (j h l k d : Nat)
    (p r : List Bool) (hp:p.length=3*d) (hd:d≤h) :
    residueRead q Z j h l k (p++r)=
      if legalWalk q (heapAddr p) d then
        residueRead q Z j (h-d) (l+walkIndex (heapAddr p) d*2^(h-d))
          (walkResidue q (heapAddr p) d k) r
      else false := by
  induction d generalizing h l k p with
  | zero=>
    have he:p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    simp [legalWalk,walkIndex,walkResidue]
  | succ d ih=>
    cases h with
    | zero=>omega
    | succ h=>
      cases p with
      | nil=>simp at hp
      | cons a p=>
        cases p with
        | nil=>simp at hp;omega
        | cons b p=>
          cases p with
          | nil=>simp at hp;omega
          | cons c p=>
            have hp':p.length=3*d := by simp at hp;omega
            have hd':d≤h := by omega
            change residueRead q Z j (h+1) l k (a::b::c::(p++r))=
              if legalWalk q (heapAddr ([a,b,c]++p)) (d+1) then
                residueRead q Z j (h+1-(d+1)) (l+walkIndex (heapAddr ([a,b,c]++p)) (d+1)*2^(h+1-(d+1)))
                  (walkResidue q (heapAddr ([a,b,c]++p)) (d+1) k) r
              else false
            rw [residueRead,legalWalk_cons q a b c p d hp',walkIndex_cons a b c p d hp',walkResidue_cons q k a b c p d hp']
            have he:h+1-(d+1)=h-d := by omega
            rw [he]
            by_cases H:branchNum a b<q
            · by_cases HW:legalWalk q (heapAddr p) d
              · simp only [H,HW,true_and,if_true]
                cases c
                · simp [ih h l _ p hp' hd',HW]
                · have hpow:2^d*2^(h-d)=2^h := by rw [←pow_add,show d+(h-d)=h by omega]
                  simp only [if_true]
                  rw [ih h (l+2^h) _ p hp' hd',if_pos HW]
                  congr 1
                  rw [Nat.add_mul,hpow,Nat.add_assoc]
              · simp only [H,HW,true_and,if_true,if_false]
                cases c <;> simp [ih h _ _ p hp' hd',HW]
            · simp [H]

theorem hostTree_partial {k : Nat} (s : Nat→Perfect k) (g i : Nat) (p : List Bool)
    (hp:p.length≤g) :
    nodeValue (hostTree s g i) p=
      treeValue (hostTree s (g-p.length) (i+pathNumber p*2^(g-p.length))) := by
  induction p generalizing g i with
  | nil=>simp [pathNumber,heapAddr,nodeValue_nil]
  | cons b p ih=>
    cases g with
    | zero=>simp at hp
    | succ g=>
      have hP:p.length≤g := by simp at hp;omega
      have hlen:g+1-(b::p).length=g-p.length := by simp
      have hnum:pathNumber (b::p)=(if b then 2^p.length else 0)+pathNumber p := by
        unfold pathNumber
        rw [heapAddr_cons]
        simp only [List.length_cons,pow_succ]
        have hB:= (heapAddr_bounds p).1
        cases b <;> simp <;> omega
      rw [hostTree]
      rw [nodeValue_cons,hlen,hnum]
      have he:2^p.length*2^(g-p.length)=2^g := by rw [←pow_add,show p.length+(g-p.length)=g by omega]
      cases b
      · simpa using ih g i hP
      · simp only [if_true]
        rw [ih g (i+2^g) hP,Nat.add_mul,he,Nat.add_assoc]

theorem partialSuffix_length (p : List Bool) :
    (p.take (3*(p.length/3))).length=3*(p.length/3) ∧
    (p.drop (3*(p.length/3))).length=p.length%3 := by
  have h:=Nat.mod_add_div p.length 3
  simp [List.length_take,List.length_drop, min_eq_left (by omega : 3*(p.length/3)≤p.length)]
  omega

theorem heapAddr_short_suffix (p : List Bool) (d : Nat) (hd:d≤p.length) :
    heapAddr p%2^d=pathNumber (p.drop (p.length-d)) := by
  have he:(p.drop (p.length-d)).length=d := by simp;omega
  have hh:=heapAddr_remainder (p.take (p.length-d)) (p.drop (p.length-d))
  rw [List.take_append_drop,he] at hh
  exact hh

#print axioms residueRead_completed
#print axioms hostTree_partial
#print axioms partialSuffix_length
#print axioms heapAddr_short_suffix
end
end PaperI.MFV
