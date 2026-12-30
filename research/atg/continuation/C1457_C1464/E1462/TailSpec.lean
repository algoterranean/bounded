import ModeBodyLink
import DestinationEmit
import FlaggedWire
/-! Exact decomposition of the actual two 36-row flag blocks into a
single reusable variable destination and fixed literal action suffixes. -/
namespace ATG.PaperII.TailSpec1462
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.PhysicalSourceFlag1300
open ATG.PaperII.FlaggedWire1325

def suffix (j:Nat) (b:Bool):Bits:=blocks (beBits 2) [j/3%3,j%3,1,1,1,if b then 2 else 1]

def suffixes:List Bits:=(List.range 36).map (fun j=>suffix j true)++(List.range 36).map (fun j=>suffix j false)

theorem suffix_length (j:Nat) (b:Bool):(suffix j b).length=12:=by simp [suffix,blocks,beBits_length]

theorem suffixes_length:suffixes.length=72:=by decide

theorem row_exact (q j:Nat) (b:Bool):rowBits .search (q+2) (flagRow q j b)=beBits (width (q+2)) (q+2)++suffix j b:=rfl

theorem tail_exact (q:Nat):tailBody q=(suffixes.map (fun a=>beBits (width (q+2)) (q+2)++a)).flatten:=by
  simp [tailBody,flagBlock,bodyBits,blocks,suffixes,List.map_append,List.map_map,Function.comp_def,row_exact]

theorem full_mark_exact (H:Code) (hH:Legal .search H):
    ATG.PaperII.ModeBodyLink1454.emit H++tailBody H.q++[true]=markedCode .search (flagged H):=by
  have h:=serializeBody_exact H hH
  simpa [serializeBody,mark,ATG.PaperII.ModeBodyLink1454.emit,
    ATG.PaperII.WidthRegister1341.widthHeader,List.append_assoc] using h

#print axioms tail_exact
#print axioms full_mark_exact
end ATG.PaperII.TailSpec1462
