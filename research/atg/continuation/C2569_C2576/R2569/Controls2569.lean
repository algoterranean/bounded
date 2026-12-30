import HistoricalBridge2569
open EFNative2545 ATG.PaperII
#eval do
  let raw ← IO.FS.readBinFile "../../C2561_C2568/R2561/tiny.raw.bits"
  let ef ← IO.FS.readBinFile "../../C2561_C2568/R2561/tiny.ef.bits"
  let F := raw.data.toList.map (·==1)
  if wordBytes F  !=  raw then throw (IO.userError "literal raw bytes mismatch")
  if !(historicEF F ef) then throw (IO.userError "actual EF rejected")
  if RawParser.verify F [false,true] || RawParser.verify F [true,true] then
    throw (IO.userError "historical witness accepted")
  let demo := encodeCNF [[⟨1,false⟩,⟨0,true⟩,⟨0,true⟩],[⟨1,true⟩,⟨1,false⟩]]
  if !RawParser.verify demo [true,true,true] then throw (IO.userError "positive historical control")
  match parseRaw (wordBytes demo) with
  | none=>throw (IO.userError "positive bytes parse rejected")
  | some (cs,n)=>
    if n != 2 || cs.size != 2 || cs[0]!.size != 2 || cs[1]!.size != 2 then
      throw (IO.userError "canonical clause mismatch")
  IO.println s!"PASS historicEF literal raw {raw.size}, proof {ef.size}; historical Val both assignments false; duplicate/tautology positive raw parsed canonical clauses"
