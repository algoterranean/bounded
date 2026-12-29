namespace ROOT2191
open ATG.BinaryPVFormation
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
#eval do IO.FS.writeFile "/tmp/ROOT2191-valcode.txt" (codeText valCode)
         IO.println s!"actual parser AST bytes {(codeText valCode).length}"
end ROOT2191
