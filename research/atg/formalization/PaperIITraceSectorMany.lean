import PaperIITraceInputHead
import PaperIIPCMTablesBackMany
/-! Actual fixed sequence of packed row-field sector scans with exact
native phase-list offsets; no externally indexed cell read is inserted.
After a scan pass the work tape remains unchanged, and the physical head
is at the true next sector boundary. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.TraceSectorMany
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMFiveSector renaming offset -> sectorOffset
open PCMFiveSector (Packed adjacent)
open PCMClockSplice (Good)
open PCMNativePhaseList (Phase offset spec transfer)
open PCMSearchPhase (cfg2 run)
open PCMCutoff (iter iter_add)
open TraceSectorEmit (Mode stride sectorBits)

def phase (m:Mode) (M:Bool):Phase:=(TraceSectorEmit.spec m,M)
def phases (m:Mode) (M:Bool) (n:Nat):List Phase:=List.replicate n (phase m M)
def bits (m:Mode) (H:Nat→Nat) (D:Nat→Nat→Nat) (L i n:Nat):Word:=
  (List.range n).flatMap (fun j=>sectorBits m (H (i+j)) (D (i+j)) (L+1))

theorem scanMany (pre post:List Phase) (m:Mode) (M:Bool) (X:Word)
    (T b L h l i n:Nat) (A B:List Nat) (H:Nat→Nat) (D:Nat→Nat→Nat) (out:Word)
    (hh:h≤X.length+1) (gB:Good B) (pack:Packed A b L H D) (hn:i+n≤5) :
    ∃ t≤n*(3+(L+1)*stride m),
      iter (step .search (some (code (spec (pre++phases m M n++post)))) X)
        (cfg2 M T (offset pre) h (sectorOffset b L i) l A B out) t=
      cfg2 M T (offset (pre++phases m M n)) h (sectorOffset b L (i+n)) l A B
        (out++bits m H D L i n) := by
  induction n generalizing pre i out with
  | zero=>exact ⟨0,by simp,by simp [iter,phases,bits]⟩
  | succ n ih=>
    let p:=phase m M
    have hp:run p.1 X (cfg T 0 h (sectorOffset b L i) l A B out) (3+(L+1)*stride m)=
        cfg T p.1.q h (sectorOffset b L (i+1)) l A B (out++sectorBits m (H i) (D i) (L+1)):=by
      have he:=TraceSectorEmit.sector_run m X T h (sectorOffset b L i) L l (H i) A B (D i) out hh gB (pack i (by omega))
      rw [adjacent] at he
      exact he
    obtain ⟨u,hu,hU⟩:=transfer pre p (phases m M n++post) X T h (sectorOffset b L i) l (3+(L+1)*stride m)
      h (sectorOffset b L (i+1)) l A B A B out (out++sectorBits m (H i) (D i) (L+1)) (pack i (by omega)).good gB hp
    obtain ⟨v,hv,hV⟩:=ih (pre++[p]) (i+1) (out++sectorBits m (H i) (D i) (L+1)) (by omega)
    have he:pre++phases m M (n+1)++post=(pre++[p])++phases m M n++post:=by
      simp [phases,p,List.replicate_succ,List.append_assoc]
    have he':pre++phases m M (n+1)=(pre++[p])++phases m M n:=by simp [phases,p,List.replicate_succ,List.append_assoc]
    have hb:bits m H D L i (n+1)=sectorBits m (H i) (D i) (L+1)++bits m H D L (i+1) n:=by
      unfold bits
      rw [List.range_succ_eq_map]
      simp [List.flatMap_map,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]
    refine ⟨u+v,by rw [Nat.succ_mul];omega,?_⟩
    have hU':iter (step .search (some (code (spec (pre++phases m M (n+1)++post)))) X)
        (cfg2 M T (offset pre) h (sectorOffset b L i) l A B out) u=
        cfg2 M T (offset (pre++[p])) h (sectorOffset b L (i+1)) l A B
          (out++sectorBits m (H i) (D i) (L+1)):=by
      simpa [phases,p,List.replicate_succ,List.append_assoc] using hU
    rw [iter_add,hU',he,he',hb,List.append_assoc]
    simpa [Nat.add_assoc,Nat.add_comm 1] using hV
#print axioms scanMany
end ATG.PaperII.TraceSectorMany
