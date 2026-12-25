import PaperIVSeries1082ReferenceFields

/-! Standard mathematical semantic kernel for a fixed rectangular padded
binary reference checker. Positive exponent rows recur; a zero row
returns the correct base case. Arbitrary extra zero padding cannot
alter any preceding value. -/
namespace ATG.PaperIVSeries1083
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1078 ATG.PaperIVSeries1079
set_option maxHeartbeats 2000000

def PowGrid (C base e v H : Nat) (r : Nat→PowRow) : Prop :=
  0<H ∧ (r 0).exponent=e ∧ (r 0).value=v ∧
  ∀ j<H, if (r j).exponent=0 then
    (r j).child=0 ∧ (r j).square=0 ∧ (r j).value=min C 1
  else
    j+1<H ∧ (r (j+1)).exponent=(r j).exponent/2 ∧ (r j).child=(r (j+1)).value ∧
    (r j).square=capMul C (r j).child (r j).child ∧
    (r j).value=(if (r j).exponent%2=0 then (r j).square
      else capMul C (r j).square (min C base))

theorem powGrid_sound (C base e v H : Nat) (r : Nat→PowRow)
    (h : PowGrid C base e v H r) : v=capPow C base e := by
  obtain ⟨hH,he,hv,hr⟩:=h
  have hh : ∀ a (j : Nat),j<H → (r j).exponent=a →
      (r j).value=capPow C base a := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro j hj he
      have hlocal:=hr j hj
      rw [he] at hlocal
      rw [capPow.eq_1]
      by_cases hz:a=0
      · simp only [hz,if_true] at hlocal ⊢
        exact hlocal.2.2
      · simp only [hz,if_false] at hlocal ⊢
        obtain ⟨hj',he',hc,hs,hv⟩:=hlocal
        rw [hv,hs,hc,ih (a/2) (by omega) (j+1) hj' he']
  rw [←hv,←he]
  exact hh _ 0 hH rfl

def StageGrid (n H : Nat) (r : Row) (inner outer : Nat→PowRow) : Prop :=
  PowGrid (cap n r.q) 10 r.q r.inner H inner ∧
  PowGrid (cap n r.q) 10 r.inner r.outer H outer

theorem stageGrid_sound (n H : Nat) (r : Row) (inner outer : Nat→PowRow)
    (h : StageGrid n H r inner outer) : r=stageRow n r.p r.q := by
  have h1:=powGrid_sound _ _ _ _ _ _ h.1
  have h2:=powGrid_sound _ _ _ _ _ _ h.2
  cases r
  simp only [stageRow] at *
  simp [h1,h2]

def ReferenceGrid (n t H b : Nat) (r : Nat→Row)
    (inner outer : Nat→Nat→PowRow) : Prop :=
  0<t ∧ (r 0).p=1 ∧ (r 0).q=10 ∧
  (∀ i<t,StageGrid n H (r i) (inner i) (outer i)) ∧
  (∀ i<t, i+1<t → passed n (r i)=false ∧ (r (i+1)).p=nextP (r i) ∧
    (r (i+1)).q=nextQ (r i)) ∧
  (∀ i<t, i+1=t → passed n (r i)=true ∧ b=ratWord (r i).p (r i).q n)

theorem referenceGrid_sound (n t H b : Nat) (r : Nat→Row)
    (inner outer : Nat→Nat→PowRow) (h:ReferenceGrid n t H b r inner outer) :
    b=checkerBit n := by
  obtain ⟨ht,hp,hq,hstage,hn,hfinal⟩:=h
  have hs : ∀ i<t,(r i).p=ultraNum i ∧ (r i).q=ultraDen i := by
    intro i hi
    induction i with
    | zero=>exact ⟨hp,hq⟩
    | succ i ih =>
      obtain ⟨hp,hq⟩:=ih (by omega)
      have hrow:=stageGrid_sound _ _ _ _ _ (hstage i (by omega))
      obtain ⟨hf,hp',hq'⟩:=hn i (by omega) hi
      rw [hrow,hp,hq] at hf hp' hq'
      have hh:=stage_failed_schedule n i hf
      exact ⟨hp'.trans hh.1,hq'.trans hh.2⟩
  let i:=t-1
  have hi:i<t:=by dsimp [i];omega
  have hi':i+1=t:=by dsimp [i];omega
  obtain ⟨hp,hq⟩:=hs i hi
  obtain ⟨hf,hb⟩:=hfinal i hi hi'
  have hrow:=stageGrid_sound _ _ _ _ _ (hstage i hi)
  rw [hrow,hp,hq] at hf
  rw [hp,hq] at hb
  exact hb.trans ((stage_pass_schedule n i hf).trans (checker_correct n).2.symm)

end ATG.PaperIVSeries1083
