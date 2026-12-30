import PaperIIFixedInput
/-! Native input-prefix specialization: run a genuine arbitrary legal
decision program on the virtual input seed ++ [false] ++ actual query.
The delimiter is represented by the physical left sentinel. All five
work tapes remain exactly the source tapes. No pack is evaluated during
specialization. -/
namespace ATG.PaperII.BatchPrefixRuntime
open PaperI.Native Loader FixedInput
abbrev Bits := PaperI.Native.Bits

def K (x : Bits) := x.length+1
def W (x : Bits) := K x + 1
def full (x F : Bits) := x ++ [false] ++ F
def mode (x : Bits) (h : Nat) := min h (K x)
def phys (x : Bits) (h : Nat) := h-K x

def vsym (x : Bits) (p a : Nat) := if p<K x then inputSymbol x p else if a=0 then 1 else a

def nextMode (x : Bits) (p a mv : Nat) :=
  if p<K x then min (moveHead p mv) (K x)
  else if a=0 ∧ mv=0 then K x-1 else K x

def nextMove (x : Bits) (p a mv : Nat) :=
  if p<K x then 1 else if a=0 ∧ mv=0 then 1 else mv

theorem mode_bound (x : Bits) (h : Nat) : mode x h < W x := by
  have := Nat.min_le_right h (K x)
  unfold W; unfold mode at *; omega

theorem full_length (x F : Bits) : (full x F).length=K x+F.length := by simp [full,K]; omega

theorem phys_zero_iff (x : Bits) (h : Nat) : phys x h=0 ↔ h≤K x := by simp [phys]; omega

theorem input_zero_iff (F : Bits) (h : Nat) : inputSymbol F h=0 ↔ h=0 := by
  unfold inputSymbol
  split
  · simp_all
  · split
    · simp_all [bitNat]
    · simp_all

theorem vsym_exact (x F : Bits) (h : Nat) :
    vsym x (mode x h) (inputSymbol F (phys x h))=inputSymbol (full x F) h := by
  by_cases hh:h<K x
  · have hm:mode x h=h:=Nat.min_eq_left (by omega)
    rw [vsym,hm,if_pos hh]
    by_cases h0:h=0
    · simp [h0,inputSymbol]
    · have hpos:h≤x.length:=by unfold K at hh; omega
      have hfull:h≤(full x F).length:=by rw [full_length];omega
      simp [inputSymbol,h0,hpos,full,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega : h-1<x.length)]
      omega
  · have hge : K x≤h:=by omega
    have hm:mode x h=K x:=Nat.min_eq_right hge
    rw [vsym,hm,if_neg (by omega)]
    simp only [input_zero_iff]
    by_cases he:h=K x
    · have h0:phys x h=0:=by simp [phys,he]
      simp [he,inputSymbol,K,phys,full,List.getD_eq_getElem?_getD,bitNat]
    · have hp:0<phys x h:=by unfold phys;omega
      have h0:h≠0:=by unfold K at hge;omega
      rw [if_neg (by omega)]
      unfold inputSymbol
      rw [if_neg (by omega : phys x h≠0),if_neg h0,full_length]
      by_cases hl:phys x h≤F.length
      · rw [if_pos hl,if_pos (by unfold phys at hl;omega : h≤K x+F.length)]
        congr 1
        unfold full
        rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp; unfold phys K at hp; omega : (x++[false]).length≤h-1)]
        have heq : h-1-(x++[false]).length=phys x h-1 := by simp [phys,K]; omega
        rw [heq]
      · rw [if_neg hl,if_neg (by unfold phys at hl;omega : ¬h≤K x+F.length)]

theorem shift_exact (x F : Bits) (h mv : Nat)
    (hh : h≤(full x F).length+1) (ha:mv<3) :
    mode x (moveInput (full x F).length h mv) =
      nextMode x (mode x h) (inputSymbol F (phys x h)) mv ∧
    phys x (moveInput (full x F).length h mv) =
      moveInput F.length (phys x h) (nextMove x (mode x h) (inputSymbol F (phys x h)) mv) := by
  rw [full_length] at hh ⊢
  by_cases hpre:h<K x
  · have hm:mode x h=h:=Nat.min_eq_left (by omega)
    have hz:phys x h=0:=by unfold phys; omega
    rw [hm,nextMode,if_pos hpre,nextMove,if_pos hpre,hz]
    unfold mode phys moveInput moveHead
    have hbound : h+mv-1≤K x := by omega
    rw [Nat.min_eq_right (by omega : h+mv-1≤K x+F.length+1)]
    rw [Nat.min_eq_right (by omega : 0+1-1≤F.length+1)]
    omega
  · have hge:K x≤h:=by omega
    have hm:mode x h=K x:=Nat.min_eq_right hge
    rw [hm,nextMode,nextMove]
    simp only [Nat.lt_irrefl,if_false,input_zero_iff]
    by_cases hb:phys x h=0 ∧ mv=0
    · rw [if_pos hb,if_pos hb]
      have he : h=K x := by unfold phys at hb;omega
      have hk : 0<K x := by unfold K;omega
      unfold mode phys moveInput moveHead
      rw [he,hb.2]
      omega
    · rw [if_neg hb,if_neg hb]
      unfold mode phys moveInput moveHead at *
      omega

#print axioms vsym_exact
#print axioms shift_exact
end ATG.PaperII.BatchPrefixRuntime
