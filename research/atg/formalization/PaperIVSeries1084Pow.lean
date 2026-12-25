import PaperIVSeries1084Eval

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- Exact semantic soundness of the literal rectangular power verifier,
including arbitrary supplied local multiplication witnesses. -/
theorem pow_literal_numeric (N : NEnv listModel) (S : SEnv listModel)
    (k h t i : E) (d : Nat) (outer : Bool)
    (hk : Stable k d) (hh : Stable h d) (ht : Stable t d) (hi : Stable i d)
    (hK:0<ev N S k d) (hI:ev N S i d<ev N S t d)
    (small : ∀ r<8+ev N S t d*(15+12*ev N S h d),
      val (ev N S k d) (S 0) r<2^ev N S k d)
    (h0:val (ev N S k d) (S 0) 4=0)
    (h1:val (ev N S k d) (S 0) 3=1)
    (h10:val (ev N S k d) (S 0) 6=10)
    (heval : Eval listModel N S (powLiteral k h t i outer d)) :
    PowNumeric (ev N S h d) (val (ev N S k d) (S 0)) (ev N S i d) outer := by
  let K:=ev N S k d
  let H:=ev N S h d
  let T:=ev N S t d
  let I:=ev N S i d
  let F:=val K (S 0)
  change F 4=0 at h0
  change F 3=1 at h1
  change F 6=10 at h10
  have hk' (j : Nat) : ev (push j N) S k (d+1)=K:=hk N S d j (le_refl _)
  have hh' (j : Nat) : ev (push j N) S h (d+1)=H:=hh N S d j (le_refl _)
  have ht' (j : Nat) : ev (push j N) S t (d+1)=T:=ht N S d j (le_refl _)
  have hi' (j : Nat) : ev (push j N) S i (d+1)=I:=hi N S d j (le_refl _)
  have heven (j : Nat) :
      0<ev (push j N) S k (d+1) := by rw [hk'];exact hK
  simp only [powLiteral,ev_conj_cons,ev_conj_nil,and_true,ev_all,ev_imp,ev_not,ev_lt,
    eval_opEqual,eval_opHalf,ev_clip,ev_power,ev_stage,ev_zero,ev_num,ev_bound,ev_succ,hk',hh',hi',ht'] at heval
  obtain ⟨he,hv,hrows⟩:=heval
  refine ⟨he,hv,?_⟩
  intro j hj
  obtain ⟨hz,hp⟩:=hrows j hj.le hj
  constructor
  · intro he0
    have hh0 : F (powerAddr H I j outer 0)=F 4:=by rw [h0];exact he0
    have hz':=hz hh0
    change F (powerAddr H I j outer 1)=F 4 ∧ F (powerAddr H I j outer 2)=F 4 ∧ F (powerAddr H I j outer 3)=F 3 at hz'
    rw [h0,h1] at hz'
    exact hz'
  · intro hpos
    have hh0 : F (powerAddr H I j outer 0)≠F 4:=by rw [h0];exact hpos
    obtain ⟨hj',hhalf,hchild,hms,hclip,hmt,hevenRow,hoddRow⟩:=hp hh0
    have hsmall1 : F (powerAddr H I j outer 1)<2^K :=
      small _ (pow_addr_small H T I j 1 outer hI hj (by decide))
    have hsmall2 : F (powerAddr H I j outer 2)<2^K :=
      small _ (pow_addr_small H T I j 2 outer hI hj (by decide))
    have hsmall10 : F 6<2^K := small _ (by omega)
    have hs := eval_opMul_value _ _ _ _ _ _ _ _
      (by simpa only [ev_power,hk',hh',hi',ev_bound] using hsmall1)
      (by simpa only [ev_power,hk',hh',hi',ev_bound] using hsmall1) hms
    have ht := eval_opMul_value _ _ _ _ _ _ _ _
      (by simpa only [ev_power,hk',hh',hi',ev_bound] using hsmall2)
      (by simpa only [ev_num,hk'] using hsmall10) hmt
    simp only [ev_power,hk',hh',hi',ev_bound,ev_num] at hs ht
    change F (powerAddr H I j outer 5)=F (powerAddr H I j outer 2)*F 6 at ht
    rw [h10] at ht
    refine ⟨hj',hhalf,hchild,hs,hclip,ht,?_,?_⟩
    · intro hEven
      apply hevenRow
      apply (eval_opEven _ _ _ _ _ (heven j)).mpr
      simpa only [ev_power,hk',hh',hi',ev_bound] using hEven
    · intro hOdd
      apply hoddRow
      intro hEven
      apply hOdd
      have h' := (eval_opEven _ _ _ _ _ (heven j)).mp hEven
      simpa only [ev_power,hk',hh',hi',ev_bound] using h'

end ATG.PaperIVSeries1084
