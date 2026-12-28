import PaperIVBalancedGateSem1083
namespace ATG.PaperIVMCVPGateExtract1096
open ATG.TwoSorted FullFormula
open ATGPaperIIIV0Arith
open ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1083
/-- Actual bounded row lookup, including gate kind and all bounds. -/
def RowAt (M:Model)(r m:M.Num)(s:SEnv M)(k a b c:M.Num)(tag:Bool):Prop :=
  strict M k m∧M.le a r∧M.le b r∧M.le c r∧Triple M r k a b c s∧(M.bit k (s 3)↔tag=true)
theorem row_and (M:Model)(r m:M.Num)(s:SEnv M)(W:M.Str)
    (hw:GateWitness M r m s W)(k a b c:M.Num)(h:RowAt M r m s k a b c true):
    M.bit c W↔M.bit a W∧M.bit b W :=by
  obtain ⟨hk,ha,hb,hc,hrow,hT⟩:=h
  have hh:=hw.2 k hk a b c ha hb hc hrow
  unfold GateSem at hh
  rw [if_pos (hT.mpr rfl)] at hh
  exact hh
theorem row_xor (M:Model)(r m:M.Num)(s:SEnv M)(W:M.Str)
    (hw:GateWitness M r m s W)(k a b c:M.Num)(h:RowAt M r m s k a b c false):
    M.bit c W↔Xor (M.bit a W) (M.bit b W) :=by
  obtain ⟨hk,ha,hb,hc,hrow,hT⟩:=h
  have hN:¬M.bit k (s 3):=by
    intro b;simpa using hT.mp b
  have hh:=hw.2 k hk a b c ha hb hc hrow
  unfold GateSem at hh
  rw [if_neg hN] at hh
  exact hh
theorem row_chart_zero (M:Model)(r m:M.Num)(s:SEnv M)(W:M.Str)
    (hw:GateWitness M r m s W)(k c:M.Num)(h:RowAt M r m s k M.zero M.zero c false):
    ¬M.bit c W :=by
  rw [row_xor M r m s W hw k M.zero M.zero c h]
  unfold Xor
  tauto
theorem row_chart_one (M:Model)(r m:M.Num)(s:SEnv M)(W:M.Str)
    (hw:GateWitness M r m s W)(k c:M.Num)(h:RowAt M r m s k M.zero M.zero c true):
    M.bit c W :=
  (row_and M r m s W hw k M.zero M.zero c h).mpr ⟨hw.1.2.2,hw.1.2.2⟩
/-- Three-row AND block: one actual AND and two chart-copy gates. -/
theorem three_and_mask (M:Model)(r m:M.Num)(s:SEnv M)(W:M.Str)
    (hw:GateWitness M r m s W)(k1 k2 k3 a b c1 c2 output:M.Num)
    (h1:RowAt M r m s k1 a b c1 true)
    (h2:RowAt M r m s k2 c1 M.zero c2 true)
    (h3:RowAt M r m s k3 c2 M.zero output true)
    (edge prev:Prop)(hmask:M.bit b W↔(edge→prev)):
    M.bit output W↔M.bit a W∧(edge→prev) :=by
  rw [row_and M r m s W hw k3 c2 M.zero output h3,
      row_and M r m s W hw k2 c1 M.zero c2 h2,
      row_and M r m s W hw k1 a b c1 h1,hmask]
  simp [hw.1.2.2]
/-- Three-row OR block: XOR(a,b), AND(a,b), then XOR of their two outputs. -/
theorem three_or_mask (M:Model)(r m:M.Num)(s:SEnv M)(W:M.Str)
    (hw:GateWitness M r m s W)(k1 k2 k3 a b c1 c2 output:M.Num)
    (h1:RowAt M r m s k1 a b c1 false)
    (h2:RowAt M r m s k2 a b c2 true)
    (h3:RowAt M r m s k3 c1 c2 output false)
    (edge prev:Prop)(hmask:M.bit b W↔(edge∧prev)):
    M.bit output W↔M.bit a W∨(edge∧prev) :=by
  rw [row_xor M r m s W hw k3 c1 c2 output h3,
      row_xor M r m s W hw k1 a b c1 h1,
      row_and M r m s W hw k2 a b c2 h2,hmask]
  unfold Xor
  tauto
#print axioms row_and
#print axioms row_xor
#print axioms row_chart_zero
#print axioms row_chart_one
#print axioms three_and_mask
#print axioms three_or_mask
end ATG.PaperIVMCVPGateExtract1096
