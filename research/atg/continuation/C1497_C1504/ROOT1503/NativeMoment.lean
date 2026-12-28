import Diagram
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteDiagram1470
namespace ATG.Root1503

def source (a b:Bool):List Call:=
  let reply (x:Bool):Reply := choose Hyes Ftaut 2 1 [x,true]
  [⟨.literal Ftaut,.literal [],reply a⟩,
   ⟨.literal Ftaut,.literal aYes,reply b⟩,
   ⟨.ifHead (.witness 0) (.literal Fno) (.literal Ftaut),.literal [false],reply false⟩,
   ⟨.ifHead (.witness 1) (.literal Fno) (.literal Ftaut),.literal [false],reply false⟩,
   ⟨.ifHead (.witness 0) (.ifHead (.witness 1) (.literal Ftaut) (.literal Fno)) (.literal Fno),.literal [false],reply false⟩]
def pairRows : List (Bool×Bool) := [false,true].flatMap (fun a=>[false,true].map (fun b=>(a,b)))
def E:Bits:=markedCode .decision Hyes
def individual (a b:Bool):List Bool :=
  let cs:=source a b
  let rs:List Reply := (cs.take 2).map (·.reply)
  (cs.drop 2).map (fun c=>match Eval E rs c.formula,Eval E rs c.challenge with
    | some F,some w=>Q E 2 F w c.reply
    | _,_=>false)
#eval pairRows.map (fun (a,b)=>(a,b,verify E 2 ((source a b).take 2),individual a b,verify E 2 (source a b)))
end ATG.Root1503
