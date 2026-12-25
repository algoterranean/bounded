import PaperIVSeries1084Pow

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- Reverse logical bridge: checked arithmetic-gate witnesses and the
numeric power topology yield literal bounded power formula evaluation. -/
theorem pow_literal_complete (N : NEnv listModel) (S : SEnv listModel)
    (k h t i : E) (d : Nat) (outer : Bool)
    (hk : Stable k d) (hh : Stable h d) (ht : Stable t d) (hi : Stable i d)
    (hK:0<ev N S k d)
    (h0:val (ev N S k d) (S 0) 4=0)
    (h1:val (ev N S k d) (S 0) 3=1)
    (hnumeric : PowNumeric (ev N S h d) (val (ev N S k d) (S 0)) (ev N S i d) outer)
    (hmul : ∀ j<ev N S h d,
      val (ev N S k d) (S 0) (powerAddr (ev N S h d) (ev N S i d) j outer 0)≠0 →
      let J : E := fun e=>.var (e-(d+1))
      Eval listModel (push j N) S (opMul k (powField h i J outer 1) (powField h i J outer 1)
        (powField h i J outer 4) (gateBaseT k h t (powGate h i J outer 0)) (d+1)) ∧
      Eval listModel (push j N) S (opMul k (powField h i J outer 2) (nE 6)
        (powField h i J outer 5) (gateBaseT k h t (powGate h i J outer 1)) (d+1))) :
    Eval listModel N S (powLiteral k h t i outer d) := by
  let K:=ev N S k d
  let H:=ev N S h d
  let T:=ev N S t d
  let I:=ev N S i d
  let F:=val K (S 0)
  change F 4=0 at h0
  change F 3=1 at h1
  have hk' (j : Nat) : ev (push j N) S k (d+1)=K:=hk N S d j (le_refl _)
  have hh' (j : Nat) : ev (push j N) S h (d+1)=H:=hh N S d j (le_refl _)
  have ht' (j : Nat) : ev (push j N) S t (d+1)=T:=ht N S d j (le_refl _)
  have hi' (j : Nat) : ev (push j N) S i (d+1)=I:=hi N S d j (le_refl _)
  have heven (j : Nat) : 0<ev (push j N) S k (d+1) := by rw [hk'];exact hK
  simp only [powLiteral,ev_conj_cons,ev_conj_nil,and_true,ev_all,ev_imp,ev_not,ev_lt,
    eval_opEqual,eval_opHalf,ev_clip,ev_power,ev_stage,ev_zero,ev_num,ev_bound,ev_succ,hk',hh',hi',ht']
  obtain ⟨he,hv,hrows⟩:=hnumeric
  dsimp only at he hv hrows
  refine ⟨he,hv,?_⟩
  intro j _ hj
  obtain ⟨hz,hp⟩:=hrows j hj
  constructor
  · intro he0
    change F (powerAddr H I j outer 0)=F 4 at he0
    rw [h0] at he0
    have hh0:=hz he0
    change F (powerAddr H I j outer 1)=F 4 ∧ F (powerAddr H I j outer 2)=F 4 ∧
      F (powerAddr H I j outer 3)=F 3
    rw [h0,h1]
    exact hh0
  · intro hpos
    change F (powerAddr H I j outer 0)≠F 4 at hpos
    rw [h0] at hpos
    obtain ⟨hj',hhc,hcc,hms,hclip,hmt,hevenRow,hoddRow⟩:=hp hpos
    obtain ⟨hms',hmt'⟩:=hmul j hj hpos
    refine ⟨hj',hhc,hcc,hms',hclip,hmt',?_,?_⟩
    · intro hEven
      apply hevenRow
      have he' := (eval_opEven _ _ _ _ _ (heven j)).mp hEven
      simpa only [ev_power,hk',hh',hi',ev_bound] using he'
    · intro hOdd
      apply hoddRow
      intro hEven
      apply hOdd
      apply (eval_opEven _ _ _ _ _ (heven j)).mpr
      simpa only [ev_power,hk',hh',hi',ev_bound] using hEven

end ATG.PaperIVSeries1084
