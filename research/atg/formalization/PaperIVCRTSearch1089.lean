import PaperIVSmallRemainder1088
import PaperIVCoordinateBitSteps1088
namespace ATG.PaperIVCRTSearch1089
open ATG.BinaryPVCut ATG.PaperIVSmallRemainder1088 ATG.PaperIVCoordinate1088

structure SearchRun where
  value : Option (List Bool)
  ticks : Nat

/-- Inspect one candidate, then advance by the large modulus if the
unary bounded search budget permits. The bit register never has to be
expanded in unary. The cap is normally the small prime minus one. -/
def search (p target : List Unit) (increment : List Bool) :
    List Unit → List Bool → SearchRun
  | fuel,cur =>
    let r := residueScan p cur
    let cost := r.ticks+2*(p.length+target.length+1)
    if r.value=target then ⟨some cur,cost⟩ else
    match fuel with
    | [] => ⟨none,cost⟩
    | _::fs =>
      let z := addPass cur increment false
      let next := search p target increment fs z.bits
      ⟨next.value,next.ticks+cost+2*z.ticks+1⟩

theorem unitList_length_inj (a b : List Unit) (h : a.length=b.length) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons u a ih =>
    cases b with
    | nil => simp at h
    | cons v b => cases u; cases v; simp only [List.length_cons,Nat.add_right_cancel_iff] at h
                  rw [ih b h]

theorem search_spec (p target : List Unit) (increment cur : List Bool)
    (fuel : List Unit) (hp : 0<p.length) (ht : target.length<p.length)
    (hw : cur.length=increment.length)
    (hb : decodeBits cur+fuel.length*decodeBits increment<2^cur.length) :
    ((∃ w,(search p target increment fuel cur).value=some w) ↔
      ∃ j≤fuel.length,(decodeBits cur+j*decodeBits increment)%p.length=target.length) ∧
    (∀ w, (search p target increment fuel cur).value=some w →
      w.length=cur.length ∧
        ∃ j≤fuel.length,decodeBits w=decodeBits cur+j*decodeBits increment ∧
          decodeBits w%p.length=target.length) ∧
    (search p target increment fuel cur).ticks≤
      (fuel.length+1)*((12*p.length+5)*cur.length+1+2*(p.length+target.length+1)+2*(cur.length+1)+1) := by
  induction fuel generalizing cur with
  | nil =>
    have hscan := residueScan_exact p cur hp
    rw [search]
    dsimp
    split
    · rename_i he
      have hm : decodeBits cur%p.length=target.length := by rw [←hscan.1,he]
      refine ⟨?_,?_,?_⟩
      · simp [hm]
      · intro w h; simp at h; subst w; exact ⟨rfl,0,by simp,by simp,hm⟩
      · simp; omega
    · rename_i hn
      have hm : decodeBits cur%p.length≠target.length := by
        intro h; apply hn; apply unitList_length_inj; rw [hscan.1,h]
      simp [hm]
      omega
  | cons u fs ih =>
    have hscan := residueScan_exact p cur hp
    rw [search]
    dsimp
    split
    · rename_i he
      have hm : decodeBits cur%p.length=target.length := by rw [←hscan.1,he]
      refine ⟨?_,?_,?_⟩
      · constructor
        · intro _; exact ⟨0,by simp,by simpa using hm⟩
        · intro _; exact ⟨cur,rfl⟩
      · intro w h; simp at h; subst w; exact ⟨rfl,0,by simp,by simp,hm⟩
      · change (residueScan p cur).ticks+2*(p.length+target.length+1) ≤
            (fs.length+1+1)*((12*p.length+5)*cur.length+1+2*(p.length+target.length+1)+2*(cur.length+1)+1)
        have hmul := Nat.le_mul_of_pos_left
          ((12*p.length+5)*cur.length+1+2*(p.length+target.length+1)+2*(cur.length+1)+1)
          (show 0<fs.length+1+1 by omega)
        omega
    · rename_i hn
      have hm : decodeBits cur%p.length≠target.length := by
        intro h; apply hn; apply unitList_length_inj; rw [hscan.1,h]
      have hb' : decodeBits cur+decodeBits increment<2^cur.length := by
        simp only [List.length_cons,Nat.add_mul,one_mul] at hb
        omega
      obtain ⟨hlen,htick,_⟩ := addPass_exact cur increment false hw
      obtain ⟨_,hval⟩ := addPass_no_overflow cur increment hw hb'
      have hbound : decodeBits (addPass cur increment false).bits+fs.length*decodeBits increment<2^(addPass cur increment false).bits.length := by
        rw [hval,hlen]
        simpa [Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hb
      obtain ⟨hex,hs,hcost⟩ := ih _ (hlen.trans hw) hbound
      change ((∃ w,(search p target increment fs (addPass cur increment false).bits).value=some w) ↔
          ∃ j≤fs.length+1,(decodeBits cur+j*decodeBits increment)%p.length=target.length) ∧ _ ∧ _
      refine ⟨?_,?_,?_⟩
      · rw [hex]
        constructor
        · rintro ⟨j,hj,he⟩
          exact ⟨j+1,by omega,by simpa [hval,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he⟩
        · rintro ⟨j,hj,he⟩
          cases j with
          | zero => exact False.elim (hm (by simpa using he))
          | succ j =>
            exact ⟨j,by omega,by simpa [hval,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he⟩
      · intro w he
        obtain ⟨hw',j,hj,hwv,hmw⟩ := hs w he
        exact ⟨hw'.trans hlen,j+1,by omega,by simpa [hval,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hwv,hmw⟩
      · rw [hlen] at hcost
        change (search p target increment fs (addPass cur increment false).bits).ticks+
          ((residueScan p cur).ticks+2*(p.length+target.length+1))+2*(addPass cur increment false).ticks+1 ≤
          (fs.length+1+1)*((12*p.length+5)*cur.length+1+2*(p.length+target.length+1)+2*(cur.length+1)+1)
        rw [Nat.add_mul,htick]
        simp only [one_mul]
        omega

#print axioms unitList_length_inj
#print axioms search_spec
end ATG.PaperIVCRTSearch1089
