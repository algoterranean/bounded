import Diagram
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteDiagram1470
#eval ([false,true].flatMap (fun a=>[false,true].map (fun b=>(a,b,verify (markedCode .decision Hyes) 2 (cacheExample a b)))))
