import PaperIVBalancedCompareRows1078

/-! A literal fresh-wire block assignment: comparator rows are not just
sound when a witness happens to exist. Every four input bits admit
an explicit true-chart extension across the nine emitted gate outputs. -/
namespace ATG.PaperIVBalanced1078
open PaperIVBalanced1077 SparsePLSPoint

inductive CompareVar
  | t | oldLess | oldEqual | a | b
  | notA | eligible | newLess | xorLess | andLess | less | xorAB | eqAB | equal
  deriving DecidableEq

def freshCompare : CompareBlock CompareVar where
  a:=.a; b:=.b; notA:=.notA; eligible:=.eligible; newLess:=.newLess
  xorLess:=.xorLess; andLess:=.andLess; less:=.less
  xorAB:=.xorAB; eqAB:=.eqAB; equal:=.equal

def freshCompareValue (a b l e : Bool) : CompareVar→Bool
  | .t => true
  | .a => a
  | .b => b
  | .oldLess => l
  | .oldEqual => e
  | .notA => !a
  | .eligible => e && !a
  | .newLess => e && !a && b
  | .xorLess => addF l (e && !a && b)
  | .andLess => mulF l (e && !a && b)
  | .less => l || (e && !a && b)
  | .xorAB => addF a b
  | .eqAB => !(addF a b)
  | .equal => e && !(addF a b)

theorem freshCompare_satisfies (a b l e : Bool) :
    satisfiesRows (freshCompareValue a b l e) (compareBlockRows .t .oldLess .oldEqual freshCompare) := by
  intro r hr
  simp [compareBlockRows,freshCompare] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases a <;> cases b <;> cases l <;> cases e <;> rfl

theorem freshCompare_unique (a b l e : Bool) (x : CompareVar→Bool)
    (ht : x .t=true) (ha : x .a=a) (hb : x .b=b)
    (hl : x .oldLess=l) (he : x .oldEqual=e)
    (h : satisfiesRows x (compareBlockRows .t .oldLess .oldEqual freshCompare)) :
    x=freshCompareValue a b l e := by
  have h1:=h (.neg .notA .a .t) (by simp [compareBlockRows,freshCompare])
  have h2:=h (.and .eligible .oldEqual .notA) (by simp [compareBlockRows,freshCompare])
  have h3:=h (.and .newLess .eligible .b) (by simp [compareBlockRows,freshCompare])
  have h4:=h (.xor .xorLess .oldLess .newLess) (by simp [compareBlockRows,freshCompare])
  have h5:=h (.and .andLess .oldLess .newLess) (by simp [compareBlockRows,freshCompare])
  have h6:=h (.xor .less .xorLess .andLess) (by simp [compareBlockRows,freshCompare])
  have h7:=h (.xor .xorAB .a .b) (by simp [compareBlockRows,freshCompare])
  have h8:=h (.neg .eqAB .xorAB .t) (by simp [compareBlockRows,freshCompare])
  have h9:=h (.and .equal .oldEqual .eqAB) (by simp [compareBlockRows,freshCompare])
  simp only [gateCondition] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  funext v
  cases v <;> simp [freshCompareValue, h1,h2,h3,h4,h5,h6,h7,h8,h9,ht,ha,hb,hl,he,xor_true,mulF]
  all_goals cases a <;> cases b <;> cases l <;> cases e <;> rfl

inductive MuxVar
  | t | select | a | b | notSelect | left | right | out
  deriving DecidableEq

def freshMux : MuxBlock MuxVar where
  select:=.select; a:=.a; b:=.b; notSelect:=.notSelect
  left:=.left; right:=.right; out:=.out

def freshMuxValue (s a b : Bool) : MuxVar→Bool
  | .t=>true
  | .select=>s
  | .a=>a
  | .b=>b
  | .notSelect=>!s
  | .left=>s && a
  | .right=>!s && b
  | .out=>mux s a b

theorem freshMux_satisfies (s a b : Bool) :
    satisfiesRows (freshMuxValue s a b) (muxBlockRows .t freshMux) := by
  intro r hr
  simp [muxBlockRows,freshMux] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> cases s <;> cases a <;> cases b <;> rfl

theorem freshMux_unique (s a b : Bool) (x : MuxVar→Bool)
    (ht : x .t=true) (hs : x .select=s) (ha : x .a=a) (hb : x .b=b)
    (h : satisfiesRows x (muxBlockRows .t freshMux)) :
    x=freshMuxValue s a b := by
  have h1:=h (.neg .notSelect .select .t) (by simp [muxBlockRows,freshMux])
  have h2:=h (.and .left .select .a) (by simp [muxBlockRows,freshMux])
  have h3:=h (.and .right .notSelect .b) (by simp [muxBlockRows,freshMux])
  have h4:=h (.xor .out .left .right) (by simp [muxBlockRows,freshMux])
  simp only [gateCondition] at h1 h2 h3 h4
  funext v
  cases v <;> simp [freshMuxValue,h1,h2,h3,h4,ht,hs,ha,hb,xor_true,mulF]
  all_goals cases s <;> cases a <;> cases b <;> rfl
end ATG.PaperIVBalanced1078
