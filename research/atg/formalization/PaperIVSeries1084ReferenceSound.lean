import PaperIVSeries1084Header
import PaperIVSeries1084Stage
import PaperIVSeries1082BinarySentence

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1082 ATG.PaperIVSeries1081.Literal
set_option maxHeartbeats 5000000

theorem literal_reference_numeric (l t b : Nat) (X Y : List Bool)
    (hr:Eval listModel (numEnv l t b) (strEnv X Y) referenceFormula) :
    ReferenceNumeric (binPrefix X l) t (3*l+10) b (val (6*l+30) Y) :=by
  obtain ⟨ht,htl,hb,hi,h3,h4,h5,h6,h7,h1,h2,hP,hQ,hs,hst⟩ :=
    reference_header_sound l t b X Y hr
  refine ⟨ht,by omega,hi,h1,h2,h7,hP,hQ,?_⟩
  intro i hI
  let N:=push i (numEnv l t b)
  let S:=strEnv X Y
  let k:=kT (free 0)
  let h:=hT (free 0)
  let T:=free 1
  let I : E:=fun e=>.var (e-1)
  have hk:Stable k 1 :=by
    unfold k kT
    exact stable_add (stable_mul (stable_num _ _) (stable_free _ _)) (stable_num _ _)
  have hh:Stable h 1 :=by
    unfold h hT
    exact stable_add (stable_mul (stable_num _ _) (stable_free _ _)) (stable_num _ _)
  have ht':Stable T 1:=stable_free 1 1
  have hi':Stable I 1:=stable_bound 0
  have hK:0<ev N S k 1:=by change 0<6*l+30;omega
  have hlt:ev N S I 1<ev N S T 1:=hI
  have hsmall:∀ r<8+ev N S T 1*(15+12*ev N S h 1),val (ev N S k 1) (S 0) r<2^ev N S k 1 :=hs
  exact stage_literal_numeric N S k h T I 1 hk hh ht' hi' hK hlt hsmall h4 h3 h6 (hst i hI)

/-- Every input accepted by the actual old-language binary reference checker
    computes the intended ultra-Liouville sequence bit. No hypotheses about
    well-formed witnesses or arithmetic soundness are externalized. -/
theorem literal_reference_sound : BinaryRefSound referenceFormula :=by
  intro l t b X Y _ _ hr
  apply numeric_reference_sound (binPrefix X l) t (3*l+10) b (val (6*l+30) Y)
  exact literal_reference_numeric l t b X Y hr

#print axioms literal_reference_numeric
#print axioms literal_reference_sound
end ATG.PaperIVSeries1084
