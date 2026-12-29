import FormedReceipt
namespace ATG.G2036
open ATG.BinaryPVFormation
noncomputable section
mutual
def codeText : {n : Nat}→Code n→String
 | _,.zero=>"z"
 | _,.succ=>"s"
 | _,.add=>"a"
 | _,.mul=>"m"
 | _,.len=>"l"
 | _,.msp=>"r"
 | _,.smash=>"h"
 | _,.compose t=>"(c "++termText t++")"
 | _,.notation g h0 h1 b=>"(n "++codeText g++" "++codeText h0++" "++codeText h1++" "++codeText b++")"
def termText : {n : Nat}→Term n→String
 | _,.var i=>"(v "++toString i.val++")"
 | _,.app f t=>"(p "++codeText f++" "++String.intercalate " " (List.ofFn (fun i=>termText (t i)))++")"
end
def exportCodes : IO Unit := do
 let a := [codeText eqCode,codeText lessCode,codeText satCode,codeText weakCode,
           codeText resCode,codeText lowCode,codeText proofCode,codeText goalCode]
 IO.FS.writeFile "/tmp/G2036-codes.txt" (String.intercalate "\n" a)
 IO.println s!"actual intrinsic Code trees exported: {a.map String.length}"
#eval exportCodes
end
end ATG.G2036
