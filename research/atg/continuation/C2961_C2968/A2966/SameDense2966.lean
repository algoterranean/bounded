import Code2966
namespace A2966
open PNP.TM A2926 PaperI.Native ATG.PaperII.Loader

theorem sameDense {n:Nat} (M:TM n) : serialize M=denseSource M := by
  simp only [serialize,denseSource,blocks,List.map_map]
  rfl

theorem serialize_length {n:Nat} (M:TM n) :
    (serialize M).length=n+2+width n+n*(4*(width n+4)) := by
  rw [sameDense,denseSource_length]

#print axioms sameDense
#print axioms serialize_length
end A2966
