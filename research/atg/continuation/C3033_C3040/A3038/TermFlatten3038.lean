import FiniteDemand3038
namespace A3038
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
noncomputable section
local notation "Bits" => PaperI.Native.Bits
set_option maxHeartbeats 1200000

inductive STerm (n:Nat):Type
  | var:Fin n→STerm n
  | base {m:Nat}:Code m→(Fin m→STerm n)→STerm n
  | select:Spec→STerm n→STerm n

def evalStd (S:Family){n:Nat}:STerm n→Args n→Nat
  | .var j,x=>x j
  | .base c ts,x=>evalCode c (fun j=>evalStd S (ts j) x)
  | .select s t,x=>S s (evalStd S t x)

def evalH (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(H:HFamily U g)
    {n:Nat}:STerm n→Env (model U g C) n→BCar U g
  | .var j,x=>x j
  | .base c ts,x=>(model U g C).func c (fun j=>evalH U g C H (ts j) x)
  | .select s t,x=>H s (evalH U g C H t x)

def termKeys (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(H:HFamily U g)
    {n:Nat}:STerm n→Env (model U g C) n→List (Key U g)
  | .var _,_=>[]
  | .base _ ts,x=>(List.ofFn (fun j=>termKeys U g C H (ts j) x)).flatten
  | .select s t,x=>(s,evalH U g C H t x)::termKeys U g C H t x

theorem demand_mono (U:Large Bits)(g:Nat→Routine)(H:HFamily U g)(a:Bits)(S:Family)
    {ds es:List (Key U g)}(h:∀ k∈ds,k∈es)(he:demandsAt U g H a es S):
    demandsAt U g H a ds S:=fun k hk=>he k (h k hk)

theorem base_function_coordinate (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)
    {n:Nat}(c:Code n)(x:Fin n→BCar U g):
    U.mem (fun a=>bchoose ((model U g C).func c x) a=evalCode c (fun j=>bchoose (x j) a)):=by
  exact (bqrep_eq _ _ _ _).mp (bchoose_eq ((model U g C).func c x))

theorem term_agreement (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(H:HFamily U g)
    {n:Nat}:(t:STerm n)→(x:Env (model U g C) n)→
    U.mem (fun a=>∀ S:Family,demandsAt U g H a (termKeys U g C H t x) S→
      bchoose (evalH U g C H t x) a=evalStd S t (fun j=>bchoose (x j) a))
  | .var j,x=>U.mono (fun a _ S _=>rfl) U.whole
  | .base c ts,x=>by
    have hall:=U.all_list (List.finRange _) (fun j a=>∀ S:Family,
      demandsAt U g H a (termKeys U g C H (ts j) x) S→
      bchoose (evalH U g C H (ts j) x) a=evalStd S (ts j) (fun j=>bchoose (x j) a))
      (fun j _=>term_agreement U g C H (ts j) x)
    have hbase:=base_function_coordinate U g C c (fun j=>evalH U g C H (ts j) x)
    apply U.mono _ (U.inter hall hbase)
    intro a ha S hs
    change bchoose ((model U g C).func c (fun j=>evalH U g C H (ts j) x)) a=
      evalCode c (fun j=>evalStd S (ts j) (fun j=>bchoose (x j) a))
    rw [ha.2]
    apply congrArg (evalCode c)
    funext j
    apply ha.1 j (List.mem_finRange j) S
    apply demand_mono U g H a S _ hs
    intro k hk
    exact List.mem_flatten.mpr ⟨termKeys U g C H (ts j) x,
      List.mem_ofFn.mpr ⟨j,rfl⟩,hk⟩
  | .select s t,x=>by
    apply U.mono _ (term_agreement U g C H t x)
    intro a ha S hs
    change bchoose (H s (evalH U g C H t x)) a=
      S s (evalStd S t (fun j=>bchoose (x j) a))
    rw [←ha S (fun k hk=>hs k (List.mem_cons_of_mem _ hk))]
    exact (hs _ (List.mem_cons_self)).symm

#print axioms demand_mono
#print axioms base_function_coordinate
#print axioms term_agreement
end
end A3038
