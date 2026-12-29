namespace D2146Controls
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.G2036 D2130 D2138 D2146 D2138Controls
-- Contradictory singleton premises x=false and x=true; genuine resolution
-- gives the empty mask using exact original record fields.
def unsatBase : Nat := 1+2*8
def unsatRows : Nat := 1+66*2^15+520*2^30
def unsatGoal : Nat := 2
#eval (eagerCode proofCode #[4,4,unsatBase,2,unsatRows,2],
       eagerCode goalCode #[1,4,unsatRows,4,unsatGoal])
-- All four assignments are checked at actual numeric base slices, independently
-- of the helper aggregate, and actual empty satCode rejects.
#eval ((List.range 4).map fun A=>
  let numeric := (List.range 2).all fun i=> eagerCode baseSatFlag #[i,4,unsatBase,A]==1
  (numeric,eagerCode (flagScan baseSatFlag) #[2,4,unsatBase,A],eagerCode satCode #[0,A]))
-- Equivalence on varied literal packed bases / all assignments, checking
-- each actual arbitrary numeric index, including empty base arrays.
#eval (((List.range 64).all fun b=> (List.range 3).all fun bc=> (List.range 4).all fun A=>
  let numeric := (List.range bc).all fun i=> eagerCode baseSatFlag #[i,4,b,A]==1
  let scan := eagerCode (flagScan baseSatFlag) #[if bc==0 then 0 else 2^(bc-1),4,b,A]
  numeric == (scan==1)),768)
-- A purported empty goal on nonempty resolved mask must fail.
#eval (eagerCode goalCode #[1,4,D2138Controls.rPack,4,2])
end D2146Controls
