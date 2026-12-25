import PaperIVSeries1084PackedMarker
import PaperIVSeries1084HeaderComplete
import PaperIVSeries1084NumericTransport
import PaperIVSeries1084ConcreteStageComplete
import PaperIVSeries1083ArenaComplete

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1078 ATG.PaperIVSeries1079 ATG.PaperIVSeries1082 ATG.PaperIVSeries1081.Literal
set_option maxHeartbeats 4000000

theorem packed_header_data (l n : Nat) (hn:n<2^l) :
    let K:=6*l+30; let H:=3*l+10; let t:=(checkerWitness n).length
    let Y:=packedReference l n; let F':=val K Y
    F' 0=n ∧ F' 3=1 ∧ F' 4=0 ∧ F' 5=2 ∧ F' 6=10 ∧ F' 7=checkerBit n ∧
    F' (stageAddr H 0 0)=1 ∧ F' (stageAddr H 0 1)=10 ∧
    (∀ r<mainSize l t,F' r<2^K) ∧
    (let A:=(mainSize l t+(2+t*(10+4*H))*(3*K+3))*(2*K+1);
      Y.length=A+1 ∧ bitAt Y A) :=by
  let t:=(checkerWitness n).length
  let H:=refH l
  let K:=refK l
  let Y:=packedReference l n
  let FF:=val K Y
  obtain ⟨ht,hH,h0,h1,h2,hb,hP,hQ,hstage⟩:=actual_reference_packed_numeric l n hn
  obtain ⟨_,_,_,h3,h4,h5,h6,_⟩ := global_fields l n
  have hprimary (r:Nat)(hr:r<8): FF r=F l n r :=
    gate_primary_value l n r hn (by unfold primaryCount;omega)
  have hlen : Y.length=(mainSize l t+(2+t*(10+4*H))*(3*K+3))*(2*K+1)+1 :=by
    rw [packedReference_actual_length]
    rfl
  refine ⟨h0,(hprimary 3 (by decide)).trans h3,(hprimary 4 (by decide)).trans h4,
    (hprimary 5 (by decide)).trans h5,(hprimary 6 (by decide)).trans h6,hb,hP,hQ,?_,hlen,?_⟩
  · intro r hr
    exact gate_primary_small l n r hn hr
  · have hm:=packed_ref_marker l n
    rw [show (packedReference l n).length=Y.length from rfl,hlen,Nat.add_sub_cancel] at hm
    exact hm

#print axioms packed_header_data
end ATG.PaperIVSeries1084
