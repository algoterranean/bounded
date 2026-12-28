import PaperIVMCVPEmitter1097

/-! Standard truth of the source-tagged acyclic chart problem. This module
evaluates explicitly ordered gate rows by finite prefix recursion over Nat.
It is deliberately distinct from the arbitrary-model TV⁰ upper bound. -/
namespace ATG.PaperIVMCVPStandardGate1098
open ATG.TwoSorted FullFormula ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATGPaperIIIV0Arith ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1083
open ATG.PaperIVMCVPEmitter1097
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def gateRun (left right:Nat→Nat)(tag:Nat→Bool):Nat→List Bool
  | 0=>[true]
  | k+1=>
    let W:=gateRun left right tag k
    W++[if tag k then W.getD (left k) false && W.getD (right k) false
        else W.getD (left k) false != W.getD (right k) false]

theorem gateRun_length (l r:Nat→Nat)(tag:Nat→Bool)(k:Nat):
    (gateRun l r tag k).length=k+1:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [gateRun,ih]

theorem getD_append_before {α:Type}(xs ys:List α)(i:Nat)(d:α)(h:i<xs.length):
    (xs++ys).getD i d=xs.getD i d:=by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem gateRun_preserve (l r:Nat→Nat)(tag:Nat→Bool)(k j i:Nat)
    (hk:k≤j)(hi:i<k+1):
    (gateRun l r tag j).getD i false=(gateRun l r tag k).getD i false:=by
  induction j generalizing k with
  | zero=>
    have he:k=0:=by omega
    subst k
    rfl
  | succ j ih=>
    by_cases he:k=j+1
    · subst k;rfl
    · have hkj:k≤j:=by omega
      rw [gateRun,getD_append_before _ _ _ _ (by rw [gateRun_length];omega)]
      exact ih k hkj hi

theorem gateRun_new (l r:Nat→Nat)(tag:Nat→Bool)(k:Nat):
    (gateRun l r tag (k+1)).getD (k+1) false=
      if tag k then (gateRun l r tag k).getD (l k) false && (gateRun l r tag k).getD (r k) false
      else (gateRun l r tag k).getD (l k) false != (gateRun l r tag k).getD (r k) false:=by
  rw [gateRun]
  simp [List.getD_eq_getElem?_getD,gateRun_length]

theorem standard_gate_witness (m:Nat)(s:SEnv stdCanonical)
    (hWF:GateWF stdCanonical m m s)(hacyc:AcyclicRows stdCanonical m s):
    ∃ W,GateWitness stdCanonical m m s W :=by
  classical
  have hrows(k:Nat)(hk:k<m):∃ a b c : Nat,a≤m∧b≤m∧c≤m∧Triple stdCanonical m k a b c s∧
      ∀ a' b' c':Nat,a'≤m→b'≤m→c'≤m→Triple stdCanonical m k a' b' c' s→
        a'=a∧b'=b∧c'=c:=hWF k ⟨Nat.le_of_lt hk,Nat.ne_of_lt hk⟩
  choose a b c hrows' using hrows
  let l (k:Nat):Nat:=if h:k<m then a k h else 0
  let r (k:Nat):Nat:=if h:k<m then b k h else 0
  let tag(k:Nat):Bool:=decide (stdCanonical.bit k (s 3))
  let V:=gateRun l r tag m
  have hlen:V.length=m+1:=gateRun_length l r tag m
  have hcanon:Canon (V++[true]):=by simp [Canon]
  let W:stdCanonical.Str:=⟨V++[true],hcanon⟩
  have hWlen:W.val.length=m+2:=by simp [W,hlen]
  have hWread(i:Nat)(hi:i<m+1):stdCanonical.bit i W↔V.getD i false=true:=by
    change rawBit i (V++[true])↔_
    unfold rawBit
    rw [←List.getD_eq_getElem?_getD,getD_append_before V _ _ _ (by omega)]
  refine ⟨W,?_,?_⟩
  · change W.val.length≤m+2 ∧ rawBit (m+1) W.val ∧ rawBit 0 W.val
    refine ⟨by omega,?_,?_⟩
    · change rawBit (m+1) (V++[true])
      simp [rawBit,hlen]
    · apply (hWread 0 (by omega)).mpr
      change (gateRun l r tag m).getD 0 false=true
      rw [gateRun_preserve l r tag 0 m 0 (by omega) (by omega)]
      rfl
  · intro k hk a' b' c' ha hb hc htr
    change Nat at k a' b' c'
    change k≤m ∧ k≠m at hk
    change a'≤m at ha
    change b'≤m at hb
    change c'≤m at hc
    have hk':k<m:=by exact Nat.lt_of_le_of_ne hk.1 hk.2
    obtain ⟨hA,hB,hC,hT,hU⟩:=hrows' k hk'
    obtain ⟨ea,eb,ec⟩:=hU a' b' c' ha hb hc htr
    subst a' b' c'
    obtain ⟨ha',hb',hc'⟩:=hacyc k hk (a k hk') (b k hk') (c k hk') hA hB hC hT
    change a k hk'≤k at ha'
    change b k hk'≤k at hb'
    change c k hk'=k+1 at hc'
    have hl:l k=a k hk':=by simp [l,hk']
    have hr:r k=b k hk':=by simp [r,hk']
    have hca:a k hk'<m+1:=by omega
    have hcb:b k hk'<m+1:=by omega
    have hcc:c k hk'<m+1:=by omega
    unfold GateSem
    rw [hWread _ hca,hWread _ hcb,hWread _ hcc]
    rw [hc']
    change (if stdCanonical.bit k (s 3) then
      (V.getD (k+1) false=true ↔ V.getD (a k hk') false=true ∧ V.getD (b k hk') false=true)
      else (V.getD (k+1) false=true ↔ Xor (V.getD (a k hk') false=true) (V.getD (b k hk') false=true)))
    have ho:V.getD (k+1) false=(gateRun l r tag (k+1)).getD (k+1) false:=
      gateRun_preserve l r tag (k+1) m (k+1) (by omega) (by omega)
    have hla:V.getD (a k hk') false=(gateRun l r tag k).getD (a k hk') false:=
      gateRun_preserve l r tag k m (a k hk') (by omega) (by omega)
    have hlb:V.getD (b k hk') false=(gateRun l r tag k).getD (b k hk') false:=
      gateRun_preserve l r tag k m (b k hk') (by omega) (by omega)
    rw [ho,hla,hlb,gateRun_new,hl,hr]
    unfold tag
    by_cases ht:stdCanonical.bit k (s 3)
    · simp [ht]
    · simp only [ht,if_false,decide_false]
      cases ea':(gateRun l r (fun k=>decide (stdCanonical.bit k (s 3))) k).getD (a k hk') false <;>
        cases eb':(gateRun l r (fun k=>decide (stdCanonical.bit k (s 3))) k).getD (b k hk') false <;>
        simp [Xor,ea',eb']

#print axioms standard_gate_witness
end
end ATG.PaperIVMCVPStandardGate1098
