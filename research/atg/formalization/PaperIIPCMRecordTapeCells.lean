import PaperIIPCMRecordTapeExact
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMRecordTapeCells
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHot
open PCMRecordCodeRow PCMRecordSlices PCMRecordHeadStep PCMRecordTapeStep PCMRecordTapeExact ConePack
def flatTrit (xs:List Nat):Word:=xs.flatMap (beBits 2)

theorem flatTrit_length (xs:List Nat) : (flatTrit xs).length=2*xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change (beBits 2 x++flatTrit xs).length=2*(xs.length+1)
    simp only [List.length_append,beBits_length,ih];omega

theorem flatTrit_set (xs:List Nat) (h a:Nat) (hh:h<xs.length) :
    flatTrit (xs.set h a)=(flatTrit xs).take (2*h)++beBits 2 a++(flatTrit xs).drop (2*h+2) := by
  induction xs generalizing h with
  | nil=>simp at hh
  | cons x xs ih=>
    cases h with
    | zero=>
      change beBits 2 a++flatTrit xs=[]++beBits 2 a++(beBits 2 x++flatTrit xs).drop 2
      rw [List.drop_append];simp [beBits_length]
    | succ h=>
      have h':h<xs.length:=by simpa using hh
      have htake:(beBits 2 x++flatTrit xs).take (2*(h+1))=beBits 2 x++(flatTrit xs).take (2*h):=by
        rw [List.take_append]
        simp [beBits_length,show 2≤2*(h+1) by omega,show 2*(h+1)-2=2*h by omega]
      have hdrop:(beBits 2 x++flatTrit xs).drop (2*(h+1)+2)=(flatTrit xs).drop (2*h+2):=by
        rw [List.drop_append]
        simp [beBits_length,show 2≤2*(h+1)+2 by omega,show 2*(h+1)+2-2=2*h+2 by omega]
      change beBits 2 x++flatTrit (xs.set h a)=_
      rw [ih h h']
      change beBits 2 x++((flatTrit xs).take (2*h)++beBits 2 a++(flatTrit xs).drop (2*h+2))=
        (beBits 2 x++flatTrit xs).take (2*(h+1))++beBits 2 a++(beBits 2 x++flatTrit xs).drop (2*(h+1)+2)
      rw [htake,hdrop]
      simp [List.append_assoc]

theorem flatTrit_injective {xs ys:List Nat} (hx:∀ a∈xs,a<3) (hy:∀ a∈ys,a<3)
    (h:flatTrit xs=flatTrit ys) : xs=ys := by
  induction xs generalizing ys with
  | nil=>
    have he:=congrArg List.length h
    rw [flatTrit_length,flatTrit_length] at he
    have hz:ys.length=0:=by simpa using he.symm
    exact (List.length_eq_zero_iff.mp hz).symm
  | cons x xs ih=>
    cases ys with
    | nil=>
      have he:=congrArg List.length h
      rw [flatTrit_length,flatTrit_length] at he
      simp at he
    | cons y ys=>
      change beBits 2 x++flatTrit xs=beBits 2 y++flatTrit ys at h
      have h1:=congrArg (List.take 2) h
      have h2:=congrArg (List.drop 2) h
      simp [beBits_length] at h1 h2
      have he:=congrArg beValue h1
      rw [beBits_value 2 x (by have :=hx x (by simp);omega),
        beBits_value 2 y (by have :=hy y (by simp);omega)] at he
      rw [he,ih (fun a ha=>hx a (by simp [ha])) (fun a ha=>hy a (by simp [ha])) h2]

theorem tapeStep_actual_cells (xs ys:List Nat) (h a:Nat)
    (hx:∀ c∈xs,c<3) (hy:∀ c∈ys,c<3) (hlen:xs.length=ys.length)
    (hh:h<xs.length) (ha:a<3) :
    tapeStepCheck (encode [oneHot xs.length h,flatTrit xs,flatTrit ys,beBits 2 a])=true ↔ ys=xs.set h a := by
  have hd:decodeHot (oneHot xs.length h).length (oneHot xs.length h)=some h := by
    rw [oneHot_length]
    exact decodeHot_exact.mpr ⟨hh,rfl⟩
  have hw:decodeTrit (beBits 2 a)=some a:=decodeTrit_encode _ ha
  rw [tapeStepCheck_exact_valid _ _ _ _ hd hw (by simp [flatTrit_length,oneHot_length])
    (by simp [flatTrit_length,oneHot_length,hlen]),←flatTrit_set xs h a hh]
  constructor
  · intro he
    apply flatTrit_injective hy _ he
    intro c hc
    have hmem: c=a ∨ c∈xs := by
      rcases List.mem_iff_getElem.mp hc with ⟨i,hi,he⟩
      by_cases h':i=h
      · subst i
        have hget:=List.getElem_set_self (a:=a) (l:=xs) (i:=h) hi
        exact Or.inl (he.symm.trans hget)
      · have hget:=List.getElem_set_ne (Ne.symm h') (l:=xs) (a:=a) (hj:=hi)
        exact Or.inr (List.mem_iff_getElem.mpr ⟨i,by simpa using hi,hget.symm.trans he⟩)
    exact hmem.elim (fun e=>e.symm ▸ ha) (fun he=>hx c he)
  · intro he;rw [he]

end ATG.PaperII.PCMRecordTapeCells
#print axioms ATG.PaperII.PCMRecordTapeCells.flatTrit_length
#print axioms ATG.PaperII.PCMRecordTapeCells.flatTrit_set
#print axioms ATG.PaperII.PCMRecordTapeCells.flatTrit_injective
#print axioms ATG.PaperII.PCMRecordTapeCells.tapeStep_actual_cells
