import PaperIIBinaryCarrier1071
import BinaryPVFOL

/-! Literal one-sorted formed binary language interpretation on the
actual source quotient. All symbol applications require represented
coordinate closure; no closure is inferred from abstract size bounds. -/
namespace ATG.PaperII.BinaryStructure1071
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.BinaryPVFormation ATG.BinaryPVFOL
open ATG.PaperII.LiteralVPVSourceHull
noncomputable section
set_option maxHeartbeats 1200000
abbrev Bits:=PaperI.Native.Bits

def BClosed (U:Large Bits)(g:Nat→Routine):Prop:=
  ∀ n (c:Code n)(r:Fin n→Bits→Nat),(∀ j,BRep U g (r j))→
    BRep U g (fun a=>evalCode c (fun j=>r j a))

def model (U:Large Bits)(g:Nat→Routine)(C:BClosed U g):Structure where
  Carrier:=BCar U g
  func:=fun c x=>bqrep (fun a=>evalCode c (fun j=>bchoose (x j) a))
    (C _ c (fun j=>bchoose (x j)) (fun j=>bchoose_rep (x j)))
  le:=fun a b=>U.mem (fun w=>bchoose a w≤bchoose b w)

theorem func_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}(c:Code n)
    (r:Fin n→Bits→Nat)(hr:∀ j,BRep U g (r j)):
    (model U g C).func c (fun j=>bqrep (r j) (hr j))=
      bqrep (fun a=>evalCode c (fun j=>r j a)) (C _ c r hr):=by
  apply (bqrep_eq _ _ _ _).mpr
  have he (j:Fin n):EqU U (bchoose (bqrep (r j) (hr j))) (r j):=
    (bqrep_eq _ _ _ _).mp (bchoose_eq (bqrep (r j) (hr j)))
  have hall:=U.all_list (List.finRange n) (fun j a=>bchoose (bqrep (r j) (hr j)) a=r j a)
    (fun j _=>he j)
  exact U.mono (fun a ha=>congrArg (evalCode c) (funext fun j=>ha j (List.mem_finRange j))) hall

theorem le_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)
    (r s:Bits→Nat)(hr:BRep U g r)(hs:BRep U g s):
    (model U g C).le (bqrep r hr) (bqrep s hs)↔U.mem (fun a=>r a≤s a):=by
  have he:EqU U (bchoose (bqrep r hr)) r:=(bqrep_eq _ _ _ _).mp (bchoose_eq (bqrep r hr))
  have hf:EqU U (bchoose (bqrep s hs)) s:=(bqrep_eq _ _ _ _).mp (bchoose_eq (bqrep s hs))
  change U.mem (fun a=>bchoose (bqrep r hr) a≤bchoose (bqrep s hs) a)↔_
  constructor <;> intro h <;> apply U.mono _ (U.inter h (U.inter he hf)) <;>
    intro a ha
  · rw [←ha.2.1,←ha.2.2];exact ha.1
  · rw [ha.2.1,ha.2.2];exact ha.1

#print axioms func_coord
#print axioms le_coord
end
end ATG.PaperII.BinaryStructure1071
