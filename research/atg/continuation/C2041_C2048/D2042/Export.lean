import ScanObject
import Export
namespace D2042Export
open ATG.BinaryPVFormation ATG.G2036 D2042
noncomputable section
def run : IO Unit := do
  let out := [codeText proofScan, codeText goalScan,codeText (.compose proofFactors.1), codeText (.compose proofFactors.2),
      codeText (.compose goalFactors.1),codeText (.compose goalFactors.2),codeText D2034.degreeCode,codeText D2034.paidCode]
  IO.FS.writeFile "/tmp/D2042-codes.txt" (String.intercalate "\n" out)
  IO.println s!"actual local/scan/clock Code trees exported lengths {out.map String.length}"
#eval run
end
end D2042Export
