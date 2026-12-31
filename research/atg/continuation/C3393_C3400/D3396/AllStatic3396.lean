import ReadA3396
import ReadB3396
import WriteA3396
import WriteB3396
import Read13Bound3393
import GlobalBound3393
namespace ATG.PAResearch.D3396
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3393
variable (A:Arithmetic.{0})(P:ModelsPA A)

-- Exhaustive static phases, all actual literal formulas. Dynamic
-- choose and finish are handled by A3393's actual global bound.
include P in
theorem staticAll3396(ρ:A.Env)(hq:ltP A A.zero (ρ 8)):StaticDest A P ρ:=by
  intro side phase slot w v hs hi h5 h26 hslot hw hv hp
  have hphase:phase=0∨phase=1∨phase=2∨phase=3∨phase=4∨phase=6∨phase=7∨phase=8∨phase=9∨phase=10∨phase=11∨phase=12∨phase=13∨phase=14∨phase=15∨phase=16∨phase=17∨phase=18∨phase=19∨phase=20∨phase=21∨phase=22∨phase=23∨phase=24∨phase=25:=by omega
  rcases hphase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact phase00Dest3396 A P ρ side slot w v hs hslot hw hv hq hp
  · exact phase01Dest3396 A P ρ side slot w v hs hslot hw hv hq hp
  · exact phase02Dest3396 A P ρ side slot w v hs hslot hw hv hq hp
  · exact phase03Dest3396 A P ρ side slot w v hs hslot hw hv hq hp
  · exact phase04Dest3396 A P ρ side slot w v hs hslot hw hv hq hp
  · exact phase06Dest3396 A P ρ side slot w v hs hslot hw hv hq hp
  · exact phase07Dest3396 A P ρ side slot w v hs hslot hw hv hq hp
  · exact phase08Dest3396 A P ρ side slot w v hs hslot hw hv hq hp
  · exact phase09Dest3396 A P ρ side slot w v hs hslot hw hv hq hp
  · exact phase10Dest3396 A P ρ side slot w v hs hslot hw hv hq hp
  · exact phase11Dest3396 A P ρ side slot w v hs hslot hw hv hq hp
  · exact phase12Dest3396 A P ρ side slot w v hs hslot hw hv hq hp
  · exact phase13Dest3396 A P ρ side slot w v hs hslot hw hv hp
  · exact phase14Dest3396 A P ρ side slot w v hs hslot hw hv hq (by simpa [paramSem3380,mul_comm A (core_of_literal_PA A P)] using hp)
  · exact phase15Dest3396 A P ρ side slot w v hs hslot hw hv hq (by simpa [paramSem3380,mul_comm A (core_of_literal_PA A P)] using hp)
  · exact phase16Dest3396 A P ρ side slot w v hs hslot hw hv hq (by simpa [paramSem3380,mul_comm A (core_of_literal_PA A P)] using hp)
  · exact phase17Dest3396 A P ρ side slot w v hs hslot hw hv hq (by simpa [paramSem3380,mul_comm A (core_of_literal_PA A P)] using hp)
  · exact phase18Dest3396 A P ρ side slot w v hs hslot hw hv hq (by simpa [paramSem3380,mul_comm A (core_of_literal_PA A P)] using hp)
  · exact phase19Dest3396 A P ρ side slot w v hs hslot hw hv hq (by simpa [paramSem3380,mul_comm A (core_of_literal_PA A P)] using hp)
  · exact phase20Dest3396 A P ρ side slot w v hs hslot hw hv hq (by simpa [paramSem3380,mul_comm A (core_of_literal_PA A P)] using hp)
  · exact phase21Dest3396 A P ρ side slot w v hs hslot hw hv hq (by simpa [paramSem3380,mul_comm A (core_of_literal_PA A P)] using hp)
  · exact phase22Dest3396 A P ρ side slot w v hs hslot hw hv hq (by simpa [paramSem3380,mul_comm A (core_of_literal_PA A P)] using hp)
  · exact phase23Dest3396 A P ρ side slot w v hs hslot hw hv hq (by simpa [paramSem3380,mul_comm A (core_of_literal_PA A P)] using hp)
  · exact phase24Dest3396 A P ρ side slot w v hs hslot hw hv hq (by simpa [paramSem3380,mul_comm A (core_of_literal_PA A P)] using hp)
  · exact phase25Dest3396 A P ρ side slot w v hs hslot hw hv hq (by simpa [paramSem3380,mul_comm A (core_of_literal_PA A P)] using hp)

#print axioms staticAll3396
end ATG.PAResearch.D3396
