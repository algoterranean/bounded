import GridDecoder2471
import PNP.TM.CleanTransducer

/-! The actual ordinary WRep output bridge from the prepared native
grid run and one concrete cleanup transducer. No general closure of
semantic FP functions is presumed. -/
namespace ATG.PaperII.SearchShadow2463
open PaperI.Native
open PaperI.ConventionalTrack PaperI.ConventionalInit
open ATG.PaperII.GridExtract2469 (payload bits)
open PNP.Intuitionistic.SATArithmetic.BlockMachine (symbolOfCode)
open PNP.TM PNP.TM.Tape PNP.TM.SegmentScan PNP.Strings PNP.Complexity
open PCMKernelClosure
noncomputable section
set_option maxHeartbeats 1800000

def GridExtractor {n:Nat}(D:TM n)(p:Polynomial):Prop:=
  ∀ (cols:List Column)(w:BitString),
    cols.flatMap (fun col=>bits (payload (symbolOfCode (col 3).value)))=mark w →
    ∃ k,k≤p.eval cols.length ∧ ∃ tape:Tape,
      steps D ⟨.running D.start,fromRight [.mark,.mark] (gridSymbols cols++[.mark])⟩ k=
        ⟨.halted .accept,tape⟩ ∧ TapeEquiv tape (initTape w)

theorem gridWidth_poly2471 (d:Nat):
    Polynomial.PolyDom (fun n=>gridWidth d n+1) :=by
  unfold gridWidth budgetCount
  repeat' first
    | exact polyDom_power d
    | exact Polynomial.polyDom_id
    | apply Polynomial.polyDom_const
    | apply Polynomial.polyDom_add

/-- A real polynomial-output ordinary transducer follows from the
actual buffered decision-grid execution and a verified final extractor.
The only remaining premise here is the physical last-grid compaction
machine, which is proved separately. -/
theorem wrep_clean_of_grid {s:Nat}(D:TM s)(q:Polynomial)(hg:GridExtractor D q)
    (f:Word→Word)(hf:WRep f):CleanPolyTimeFunction f :=by
  obtain ⟨n,M,p,d,hM⟩:=wrep_prepared_grid2471 f hf
  obtain ⟨r,hr⟩:=gridWidth_poly2471 d
  refine ⟨n+s,seq M D,Polynomial.add p (Polynomial.compose q r),?_⟩
  intro F
  obtain ⟨t,c,k,tape,ht,houtput,hsize,hk,hrun,heq⟩:=hM F
  let H:=gridWidth d F.length
  let cols:=nativeGrid F (shadowConfig t c) H
  have hbound:c.output.length≤H+1:=by
    unfold H gridWidth budgetCount
    omega
  have hpay:cols.flatMap (fun col=>bits (payload (symbolOfCode (col 3).value)))=mark (f F):=by
    unfold cols
    rw [grid_extractor_payload2471 F c t H hbound,houtput]
  obtain ⟨j,hj,out,hD,hout⟩:=hg cols (f F) hpay
  have heq':TapeEquiv tape (fromRight [.mark,.mark] (gridSymbols cols++[.mark])):=by
    simpa only [preparedTape,cols,H,List.append_nil] using heq
  obtain ⟨out',hD',hEq'⟩:=run_of_tapeEquiv D heq' hD
  obtain ⟨u,hu,hout'⟩:=seq_bounded_runs M D _ _ _ k j .accept hrun hD'
  refine ⟨u,?_,out',hout',hEq'.trans hout⟩
  have hlen:cols.length=H+1:=by simp [cols,nativeGrid]
  have hpoly:cols.length≤r.eval F.length:=by rw [hlen]; exact hr _
  have hq:j≤q.eval (r.eval F.length):=hj.trans (PNP.Complexity.Polynomial.eval_mono q hpoly)
  rw [PNP.Complexity.Polynomial.eval_add,PNP.Complexity.Polynomial.eval_compose]
  omega

#print axioms gridWidth_poly2471
#print axioms wrep_clean_of_grid
end
end ATG.PaperII.SearchShadow2463
