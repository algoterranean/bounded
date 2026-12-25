import PaperIIPCMDecisionFull
import PaperIIPCMClockSplice
import PNP.TM.Execution

/-! The actual conventional four-symbol tape is represented by two
synchronized two-track native stacks. Every represented symbol uses
nonblank trits; a stack head is at its top, with a real blank bottom
cell at the true origin. Two stacks use four physical work tapes. -/
set_option maxHeartbeats 400000
namespace ATG.PaperII.ConventionalNativeStacks
open PaperI.Native PCMDecisionFull PCMClockSplice
open PNP.TM
abbrev Sym:=PNP.TM.Symbol

def high : Sym→Nat
  | .zero=>1 | .one=>1 | .blank=>2 | .mark=>2
def low : Sym→Nat
  | .zero=>1 | .one=>2 | .blank=>1 | .mark=>2
def decode (a b:Nat):Sym:=
  if a=1 then (if b=1 then .zero else if b=2 then .one else .blank)
  else if a=2∧b=2 then .mark else .blank

theorem high_bound (s:Sym):high s<3:=by cases s <;> decide
theorem low_bound (s:Sym):low s<3:=by cases s <;> decide
theorem decode_exact (s:Sym):decode (high s) (low s)=s:=by cases s <;> decide

def track (T:Nat)(f:Sym→Nat)(xs:List Sym):List Nat:=
  ([0]++xs.reverse.map f)++List.replicate (T-xs.length) 0
theorem track_nil (T:Nat)(f:Sym→Nat):track T f []=zeroTape T:=by
  simp [track,zeroTape,List.replicate_succ]
theorem track_length (T:Nat)(f:Sym→Nat)(xs:List Sym)(h:xs.length≤T):(track T f xs).length=T+1:=by
  simp [track];omega
theorem track_good (T:Nat)(f:Sym→Nat)(xs:List Sym)(h:∀ s,f s<3):Good (track T f xs):=by
  intro x hx
  simp only [track,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (rfl|hm)|hz
  · decide
  · obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hm
    exact h s
  · have hn:=List.eq_of_mem_replicate hz
    omega

theorem track_top_cons (T:Nat)(f:Sym→Nat)(x:Sym)(xs:List Sym):
    (track T f (x::xs)).getD (x::xs).length 0=f x:=by
  unfold track
  simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.length_cons]
  rw [←List.append_assoc [0]]
  let p:List Nat:=[0]++xs.reverse.map f
  have hp:p.length=xs.length+1:=by simp [p]
  change ((p++[f x])++List.replicate (T-(xs.length+1)) 0).getD (xs.length+1) 0=_
  rw [List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hp,Nat.sub_self]
  rfl

theorem track_top_nil (T:Nat)(f:Sym→Nat):(track T f []).getD 0 0=0:=by simp [track]
theorem decoded_top (T:Nat)(xs:List Sym):
    decode ((track T high xs).getD xs.length 0) ((track T low xs).getD xs.length 0)=xs.headD .blank:=by
  cases xs with
  | nil=>
    change decode ((track T high []).getD 0 0) ((track T low []).getD 0 0)=.blank
    rw [track_top_nil,track_top_nil];rfl
  | cons x xs=>rw [track_top_cons,track_top_cons,decode_exact];rfl

theorem track_free (T:Nat)(f:Sym→Nat)(xs:List Sym):
    (track T f xs).getD (xs.length+1) 0=0:=by
  unfold track
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]


theorem track_push (T:Nat)(f:Sym→Nat)(xs:List Sym)(x:Sym)(h:xs.length<T):
    (track T f xs).set (xs.length+1) (f x)=track T f (x::xs):=by
  unfold track
  rw [List.set_append_right _ _ (by simp)]
  simp only [List.length_append,List.length_singleton,List.length_map,List.length_reverse,
    List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.length_cons,List.length_nil,Nat.zero_add]
  rw [show xs.length+1-(1+xs.length)=0 by omega]
  have he:T-xs.length=(T-(xs.length+1))+1:=by omega
  rw [he,List.replicate_succ,List.set_cons_zero]
  simp [List.append_assoc]

theorem track_pop (T:Nat)(f:Sym→Nat)(xs:List Sym)(h:xs.length≤T):
    (track T f xs).set xs.length 0=track T f xs.tail:=by
  cases xs with
  | nil=>simp [track]
  | cons x xs=>
    unfold track
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.length_cons,List.tail_cons]
    rw [←List.append_assoc [0]]
    let p:List Nat:=[0]++xs.reverse.map f
    have hp:p.length=xs.length+1:=by simp [p]
    change ((p++[f x])++List.replicate (T-(xs.length+1)) 0).set (xs.length+1) 0=
      p++List.replicate (T-xs.length) 0
    rw [List.append_assoc,List.set_append_right _ _ (by omega),hp,Nat.sub_self]
    simp only [List.singleton_append,List.set_cons_zero]
    rw [show T-xs.length=(T-(xs.length+1))+1 by simp at h;omega,List.replicate_succ]

theorem track_preserve (T:Nat)(f:Sym→Nat)(xs:List Sym)(i:Nat):
    (track T f xs).set i ((track T f xs).getD i 0)=track T f xs:=PCMRight.set_same _ _

def frame (T s h:Nat)(L R:List Sym):PaperI.Native.Config:=
  PCMDecisionFull.cfg s h L.length L.length R.length R.length 0
    (track T high L) (track T low L) (track T high R) (track T low R) (zeroTape T)
def leftPending (T s h:Nat)(L R:List Sym):PaperI.Native.Config:=
  PCMDecisionFull.cfg s h L.length L.length (R.length+1) (R.length+1) 0
    (track T high L) (track T low L) (track T high R) (track T low R) (zeroTape T)
def rightPending (T s h:Nat)(L R:List Sym):PaperI.Native.Config:=
  PCMDecisionFull.cfg s h (L.length+1) (L.length+1) R.length R.length 0
    (track T high L) (track T low L) (track T high R) (track T low R) (zeroTape T)

#print axioms decode_exact
#print axioms track_nil
#print axioms track_length
#print axioms track_good
#print axioms track_top_cons
#print axioms decoded_top
#print axioms track_free
#print axioms track_push
#print axioms track_pop
#print axioms track_preserve
end ATG.PaperII.ConventionalNativeStacks
