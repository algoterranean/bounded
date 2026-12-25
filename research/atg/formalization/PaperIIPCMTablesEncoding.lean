import PaperIIPCMKernelClosure
/-! Exact decomposition of ConePack's existing native list encoding.
Each unary-header/payload frame may be emitted in forward order; all
nested trailing markers can then be appended from the actual index
count. No encoding substitution is made. -/
namespace ATG.PaperII.PCMTablesEncoding
open PaperI.Native
def frame (w:Word):Word:=List.replicate w.length true++[false]++w
def frames (ws:List Word):Word:=ws.flatMap frame

theorem encode_frames (ws:List Word) :
    ConePack.encode ws=frames ws++List.replicate (ws.length+1) true := by
  induction ws with
  | nil=>rfl
  | cons w ws ih=>
    simp only [ConePack.encode,RawParser.pairEncode,ih,frames,List.flatMap_cons,List.length_cons]
    have h : List.replicate (ws.length+1+1) true = List.replicate (ws.length+1) true++[true] := by
      generalize ws.length+1=n
      induction n with
      | zero=>rfl
      | succ n ih=>
        change true :: List.replicate (n+1) true = true :: (List.replicate n true++[true])
        rw [ih]
    rw [h]
    simp [frame,List.append_assoc]

theorem frame_map (w:Word) : w.map (fun _=>true)=List.replicate w.length true := by
  induction w with
  | nil=>rfl
  | cons b bs ih=>simp [ih,List.replicate_succ]
theorem header_payload (prior w:Word) :
    ((prior++w.map (fun _=>true))++[false])++w=prior++frame w := by
  simp [frame,frame_map,List.append_assoc]

theorem tabulate_frames (f:Word→Word) (x:Word) :
    PCMKernelClosure.tabulate f x=
      frames ((List.range (x.length+1)).map (fun i=>f (List.replicate i true)))++
      List.replicate (x.length+2) true := by
  unfold PCMKernelClosure.tabulate
  rw [encode_frames]
  simp
#print axioms encode_frames
#print axioms frame_map
#print axioms header_payload
#print axioms tabulate_frames
end ATG.PaperII.PCMTablesEncoding
