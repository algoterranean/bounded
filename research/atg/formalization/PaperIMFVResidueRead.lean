import PaperIMFVHeapArray

/-! Reverse direction at every individual residue-tree node. Given a
supplied prefix array, compute the node by the endpoint row test after
following only its own binary path, never recursively evaluating both
children of an unseen subtree. -/
namespace PaperI.MFV
open PaperI.Native PaperI.NativeFormula ATGPaperIIIModSyntax
noncomputable section
set_option maxHeartbeats 2000000

def branchNum (b c : Bool) : Nat := (if b then 2 else 0)+(if c then 1 else 0)

def residueSlot (q : Nat) (X : Bits) (j h l k r : Nat) : Perfect (3*h+1) :=
  if r<q then .gate true (residueTree q X j h l r)
    (residueTree q X j h (l+2^h) ((k+q-r)%q))
  else uniform (3*h+1) false

def branchLookup (q : Nat) (Z : Bits) (j h l k r : Nat) : Bool :=
  if r<q then intervalLookup q Z j h l r && intervalLookup q Z j h (l+2^h) ((k+q-r)%q)
  else false

theorem nodeValue_nil {h : Nat} (T : Perfect h) : nodeValue T []=treeValue T := by cases T <;> rfl

theorem nodeValue_cons {h : Nat} (b : Bool) (L R : Perfect h) (c : Bool) (p : List Bool) :
    nodeValue (.gate b L R) (c::p)=if c then nodeValue R p else nodeValue L p := by
  cases c <;> rfl

theorem uniform_false_node (h : Nat) (p : List Bool) : nodeValue (uniform h false) p=false := by
  induction h generalizing p with
  | zero=>cases p <;> rfl
  | succ h ih=>
    cases p with
    | nil=>rw [nodeValue_nil,uniform_value]
    | cons c p=>unfold uniform;rw [nodeValue_cons];simp [ih]

theorem branchLookup_exact (q : Nat) (hq:q=2∨q=3) (t : Nat) (X Z : Bits)
    (hm:ModLocal q t X Z) (j h l k r : Nat) (hj:j≤t) (hk:k<q) :
    branchLookup q Z j h l k r=treeValue (residueSlot q X j h l k r) := by
  unfold branchLookup residueSlot
  by_cases hr:r<q
  · rw [if_pos hr,if_pos hr]
    have hs:q>0 := by omega
    have hL:intervalLookup q Z j h l r=treeValue (residueTree q X j h l r) :=
      Bool.eq_iff_iff.mpr ((intervalLookup_exact q hq t X Z hm j h l r hj hr).trans (residueTree_value q hq X j h l r hr).symm)
    have hR:intervalLookup q Z j h (l+2^h) ((k+q-r)%q)=treeValue (residueTree q X j h (l+2^h) ((k+q-r)%q)) :=
      Bool.eq_iff_iff.mpr ((intervalLookup_exact q hq t X Z hm j h (l+2^h) _ hj (Nat.mod_lt _ hs)).trans
        (residueTree_value q hq X j h (l+2^h) _ (Nat.mod_lt _ hs)).symm)
    rw [hL,hR]
    rfl
  · rw [if_neg hr,if_neg hr,uniform_value]

def residueRead (q : Nat) (Z : Bits) (j : Nat) : (h : Nat)→Nat→Nat→List Bool→Bool
  | 0,l,k,[]=>intervalLookup q Z j 0 l k
  | 0,_,_,_::_=>false
  | h+1,l,k,[]=>intervalLookup q Z j (h+1) l k
  | h+1,l,k,[b]=>if b then branchLookup q Z j h l k 2 || branchLookup q Z j h l k 3
    else branchLookup q Z j h l k 0 || branchLookup q Z j h l k 1
  | h+1,l,k,[b,c]=>branchLookup q Z j h l k (branchNum b c)
  | h+1,l,k,b::c::side::p=>
    let r:=branchNum b c
    if r<q then
      if side then residueRead q Z j h (l+2^h) ((k+q-r)%q) p
      else residueRead q Z j h l r p
    else false

theorem residueRead_exact (q : Nat) (hq:q=2∨q=3) (t : Nat) (X Z : Bits)
    (hm:ModLocal q t X Z) (j h l k : Nat) (hj:j≤t) (hk:k<q) (p : List Bool) :
    residueRead q Z j h l k p=nodeValue (residueTree q X j h l k) p := by
  have hroot (h l k : Nat) (hk:k<q) :
      intervalLookup q Z j h l k=treeValue (residueTree q X j h l k) :=
    Bool.eq_iff_iff.mpr ((intervalLookup_exact q hq t X Z hm j h l k hj hk).trans (residueTree_value q hq X j h l k hk).symm)
  induction h generalizing l k p with
  | zero=>
    cases p with
    | nil=>rw [residueRead,nodeValue_nil];exact hroot 0 l k hk
    | cons b p=>rfl
  | succ h ih=>
    cases p with
    | nil=>rw [residueRead,nodeValue_nil];exact hroot (h+1) l k hk
    | cons b tail=>
      have hslot (r : Nat) := branchLookup_exact q hq t X Z hm j h l k r hj hk
      let S:=residueSlot q X j h l k
      have htree:residueTree q X j (h+1) l k=.gate false (.gate false (S 0) (S 1)) (.gate false (S 2) (S 3)) := rfl
      rw [htree,nodeValue_cons]
      cases tail with
      | nil=>
        cases b <;> simp [residueRead,nodeValue_nil,treeValue,hslot,S]
      | cons c tail=>
        have hsel : (if b then nodeValue (.gate false (S 2) (S 3)) (c::tail)
            else nodeValue (.gate false (S 0) (S 1)) (c::tail))=nodeValue (S (branchNum b c)) tail := by
          rw [nodeValue_cons,nodeValue_cons]
          cases b <;> cases c <;> rfl
        rw [hsel]
        cases tail with
        | nil=>rw [residueRead,nodeValue_nil];exact hslot _
        | cons side p=>
          rw [residueRead]
          change _=nodeValue (residueSlot q X j h l k (branchNum b c)) (side::p)
          unfold residueSlot
          split
          · rename_i hr
            rw [nodeValue_cons]
            cases side
            · simp only [Bool.false_eq_true,if_false]
              exact ih l _ hr p
            · simp only [if_true]
              exact ih (l+2^h) _ (Nat.mod_lt _ (by omega)) p
          · exact (uniform_false_node _ _).symm

#print axioms nodeValue_nil
#print axioms nodeValue_cons
#print axioms uniform_false_node
#print axioms branchLookup_exact
#print axioms residueRead_exact
end
end PaperI.MFV
