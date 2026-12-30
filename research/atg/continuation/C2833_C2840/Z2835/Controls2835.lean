import LogDepth2835
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace Z2835
open ATG.PaperII Z2819 Z2827

-- Deliberately sparse variable numbers: width 14, but four distinct IDs.
def sparse : CNF := [[⟨2,true⟩,⟨5,false⟩],[⟨2,false⟩],
    [⟨9,true⟩,⟨13,false⟩],[⟨13,true⟩],[]]
def leaf:Tree:=.leaf [false,true] [true]
-- Here leaf checker deliberately serves as a wiring test and accepts only
-- a literal empty clause plus this specific word. No PC complexity claim.
def testPrime (p:Word):Bool:=p==[false,true]
def testField (_:Word)(f z:Word):Bool:=
  z==[true] && ((RawParser.parse f).getD []).any List.isEmpty
def tree1:Tree:=.split 2 leaf leaf
def tree2:Tree:=.split 2 (.split 13 leaf leaf) (.split 9 leaf leaf)
def badHole:Tree:=.split 1 leaf leaf

theorem sparse_counts : (varCount sparse,formulaWidth sparse,logCap sparse,minusCap sparse)=(4,14,2,1):=by decide
theorem sparse_log2_accept : Mlog testPrime testField (encodeCNF sparse) (encodeTree tree2)=true:=by decide
theorem sparse_minus_reject : MlogMinus testPrime testField (encodeCNF sparse) (encodeTree tree2)=false:=by decide
theorem sparse_minus_accept : MlogMinus testPrime testField (encodeCNF sparse) (encodeTree tree1)=true:=by decide
theorem sparse_hole_reject : Mlog testPrime testField (encodeCNF sparse) (encodeTree badHole)=false:=by decide
#print axioms sparse_counts
#print axioms sparse_log2_accept
#print axioms sparse_minus_reject
#print axioms sparse_minus_accept
#print axioms sparse_hole_reject
end Z2835
