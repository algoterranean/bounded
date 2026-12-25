import PaperIMFVPartialWalk

/-! Complete standard numeric-address semantics of the reverse output
array. At a residue node, only one path metadata record and at most four
endpoint-row tests are needed. Host nodes use a bounded OR over slots. -/
namespace PaperI.MFV
open PaperI.Native ATGPaperIIIModSyntax
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000

def phaseRead (q : Nat) (Z : Bits) (j m l k r b : Nat) : Bool :=
  if r=0 then intervalLookup q Z j m l k
  else if m=0 then false
  else if r=1 then branchLookup q Z j (m-1) l k (2*b) || branchLookup q Z j (m-1) l k (2*b+1)
  else if r=2 then branchLookup q Z j (m-1) l k b
  else false

theorem phaseRead_exact (q : Nat) (Z : Bits) (j m l k : Nat) (p : List Bool)
    (hp:p.length≤2) :
    phaseRead q Z j m l k p.length (pathNumber p)=residueRead q Z j m l k p := by
  cases p with
  | nil=>cases m <;> simp [phaseRead,residueRead]
  | cons a p=>
    cases p with
    | nil=>
      cases m with
      | zero=>simp [phaseRead,residueRead]
      | succ m=>cases a <;> rfl
    | cons b p=>
      have hn:p=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hp;omega)
      subst p
      cases m with
      | zero=>simp [phaseRead,residueRead]
      | succ m=>cases a <;> cases b <;> rfl

def residueNumericRead (q : Nat) (Z : Bits) (j h k v D : Nat) : Bool :=
  let d:=D/3
  let r:=D%3
  let w:=v/2^r
  if legalWalk q w d then
    phaseRead q Z j (h-d) (walkIndex w d*2^(h-d)) (walkResidue q w d k) r (v%2^r)
  else false

theorem residueNumericRead_exact (q : Nat) (Z : Bits) (j h k : Nat) (a p : List Bool)
    (hp:p.length≤3*h) :
    residueNumericRead q Z j h k (heapAddr (a++p)) p.length=residueRead q Z j h 0 k p := by
  let d:=p.length/3
  let r:=p.length%3
  let w:=p.take (3*d)
  let tail:=p.drop (3*d)
  have hP:=partialSuffix_length p
  have hW:w.length=3*d := hP.1
  have hT:tail.length=r := hP.2
  have hr:r<3 := Nat.mod_lt _ (by decide)
  have hd:d≤h := by unfold d;omega
  have he:w++tail=p := List.take_append_drop _ _
  have haddr:heapAddr (a++p)/2^r=heapAddr (a++w) := by
    have hh:=heapAddr_quotient (a++w) tail
    rw [List.append_assoc,he,hT] at hh
    exact hh
  have hrem:heapAddr (a++p)%2^r=pathNumber tail := by
    have hh:=heapAddr_remainder (a++w) tail
    rw [List.append_assoc,he,hT] at hh
    exact hh
  have hL:legalWalk q (heapAddr (a++w)) d↔legalWalk q (heapAddr w) d := by
    unfold legalWalk
    constructor <;> intro H i hi
    · rw [←pairDigit_suffix a w i (by omega)];exact H i hi
    · rw [pairDigit_suffix a w i (by omega)];exact H i hi
  have hI:walkIndex (heapAddr (a++w)) d=walkIndex (heapAddr w) d :=
    walkIndex_congr _ _ _ (fun i hi=>sideDigit_suffix a w i (by omega))
  have hR:walkResidue q (heapAddr (a++w)) d k=walkResidue q (heapAddr w) d k :=
    walkResidue_congr q _ _ _ _ (fun i hi=>⟨pairDigit_suffix a w i (by omega),sideDigit_suffix a w i (by omega)⟩)
  unfold residueNumericRead
  change (if legalWalk q (heapAddr (a++p)/2^r) d then phaseRead q Z j (h-d)
      (walkIndex (heapAddr (a++p)/2^r) d*2^(h-d)) (walkResidue q (heapAddr (a++p)/2^r) d k) r
      (heapAddr (a++p)%2^r) else false)=_
  rw [haddr,hrem,hL,hI,hR,←hT,phaseRead_exact _ _ _ _ _ _ _ (by omega)]
  have hh:=residueRead_completed q Z j h 0 k d w tail hW hd
  rw [he,Nat.zero_add] at hh
  exact hh.symm

def reverseValue (q : Nat) (Z : Bits) (t h g v : Nat) : Bool :=
  if v=0 then true
  else
    let depth:=v.log2
    if depth<g then
      let B:=2^(g-depth)
      let l:=(v-2^depth)*B
      (List.range B).any (fun r=>slotRead q Z t h (l+r) [])
    else
      let D:=depth-g
      let s:=v/2^D-2^g
      if s=(t+1)*q then true
      else if s<(t+1)*q then residueNumericRead q Z (s/q) h (s%q) v D
      else false

theorem reverseValue_exact (q : Nat) (hq:q=2∨q=3) (t : Nat) (X Z : Bits)
    (hm:ModLocal q t X Z) (h g v : Nat) (hg:(t+1)*q<2^g) (hv:v<2*2^(3*h+g)) :
    reverseValue q Z t h g v=nodeValue (mfvHost q X t h g) (pathOf v) := by
  by_cases h0:v=0
  · subst v
    have hp:pathOf 0=[] := by simp [pathOf]
    rw [hp,reverseValue,if_pos rfl,nodeValue_nil]
    symm
    unfold mfvHost
    apply (hostTree_value _ _ _).mpr
    refine ⟨(t+1)*q,hg,?_⟩
    simp [residueSlots,uniform_value]
  · have hs:=pathOf_spec v h0
    have hp:(pathOf v).length≤3*h+g := by
      have hb:=heapAddr_bounds (pathOf v)
      rw [hs.2] at hb
      by_contra! hn
      have hh:=Nat.pow_le_pow_right (by decide:0<2) (show 3*h+g+1≤(pathOf v).length by omega)
      rw [pow_succ] at hh
      omega
    unfold reverseValue
    rw [if_neg h0]
    by_cases hG:v.log2<g
    · rw [if_pos hG]
      unfold mfvHost
      rw [hostTree_partial _ _ _ _ (by omega),hs.1,pathNumber,hs.1,hs.2,Nat.zero_add]
      apply Bool.eq_iff_iff.mpr
      rw [hostTree_value]
      simp only [List.any_eq_true,List.mem_range]
      constructor
      · rintro ⟨r,hr,hR⟩
        refine ⟨r,hr,?_⟩
        rwa [slotRead_exact q hq t X Z hm h _ [] (by simp),nodeValue_nil] at hR
      · rintro ⟨r,hr,hR⟩
        refine ⟨r,hr,?_⟩
        rwa [slotRead_exact q hq t X Z hm h _ [] (by simp),nodeValue_nil]
    · rw [if_neg hG]
      let a:=(pathOf v).take g
      let p:=(pathOf v).drop g
      have hA:a.length=g := by unfold a; simp [List.length_take,hs.1,show g≤v.log2 by omega]
      have hP:p.length=v.log2-g := by simp [p,hs.1]
      have hpp:p.length≤3*h := by omega
      have he:a++p=pathOf v := List.take_append_drop _ _
      have hslot:heapAddr a=v/2^(v.log2-g) := pathOf_prefix_number v g h0 (by omega)
      unfold mfvHost
      rw [hostTree_value_after _ _ _ _ (by omega),Nat.zero_add]
      change _=nodeValue (residueSlots q X t h (pathNumber a)) p
      have hn:pathNumber a=v/2^(v.log2-g)-2^g := by rw [pathNumber,hA,hslot]
      dsimp only
      rw [←hn]
      unfold residueSlots
      by_cases hS:pathNumber a=(t+1)*q
      · rw [if_pos hS,if_neg (by omega),uniform_node _ _ _ hpp]
        simp [hS]
      · rw [if_neg hS]
        by_cases hT:pathNumber a<(t+1)*q
        · rw [if_pos hT,if_pos hT]
          have hj:pathNumber a/q≤t := by
            have hq0:0<q := by omega
            have hh: pathNumber a/q<t+1 := (Nat.div_lt_iff_lt_mul hq0).mpr hT
            omega
          have hK:pathNumber a%q<q := Nat.mod_lt _ (by omega)
          have haddr:heapAddr (a++p)=v := (congrArg heapAddr he).trans hs.2
          have hR:=residueNumericRead_exact q Z (pathNumber a/q) h (pathNumber a%q) a p hpp
          rw [haddr,hP] at hR
          rw [hR]
          exact residueRead_exact q hq t X Z hm _ h 0 _ hj hK p
        · rw [if_neg hT,if_neg hT,uniform_node _ _ _ hpp]
          simp [hS]

#print axioms phaseRead_exact
#print axioms residueNumericRead_exact
#print axioms reverseValue_exact
end
end PaperI.MFV
