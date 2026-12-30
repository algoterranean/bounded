import Diagram
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteDiagram1470
#eval (endpoint mixed Fno 6, endpoint mixed Fyes 6,v Fyes aYes)
#eval (noReply.packed.length,yesReply.packed.length,noReply.clock.length,yesReply.clock.length)
#eval (Q (markedCode .decision mixed) 2 Fno [] noReply,Q (markedCode .decision mixed) 2 Fyes [] yesReply)
#eval verify (markedCode .decision mixed) 2 sample
#eval verify (markedCode .decision mixed) 2 (sample++[⟨.literal Fyes,.take 1 (.trace 0),{yesReply with assignment:=[true]}⟩])
#eval verify (markedCode .decision Hno) 2 [
  ⟨.literal Fyes,.literal [],choose Hno Fyes 2 1 []⟩,
  ⟨.literal Fyes,.literal aYes,choose Hno Fyes 2 1 []⟩]
#eval verify (markedCode .decision Hyes) 2 [
  ⟨.literal Fyes,.literal [],choose Hyes Fyes 2 1 aYes⟩,
  ⟨.literal Fyes,.literal aYes,choose Hyes Fyes 2 1 aYes⟩]
#eval (Q (markedCode .decision mixed) 2 Ftaut [] replyFalse,Q (markedCode .decision mixed) 2 Ftaut [] replyTrue)
#eval verify (markedCode .decision mixed) 2 [⟨.literal Ftaut,.literal [],replyFalse⟩,⟨.literal Ftaut,.literal [],replyTrue⟩]
#eval verify (markedCode .decision mixed) 2 [⟨.literal Ftaut,.literal [],replyFalse⟩,⟨.literal Ftaut,.literal aYes,replyTrue⟩]
#eval Q (markedCode .decision Hno) 2 Fyes [] {choose Hno Fyes 2 1 [] with packed:=[]}
#eval Q (markedCode .decision Hno) 2 Fyes [] {choose Hno Fyes 2 1 [] with clock:=[]}
#eval verify (markedCode .decision Hyes) 2 [⟨.literal Fyes,.witness 0,choose Hyes Fyes 2 1 aYes⟩]
#eval verifyBounded 1 (markedCode .decision Hyes) 2 [⟨.literal Fyes,.literal [],choose Hyes Fyes 2 1 aYes⟩]
