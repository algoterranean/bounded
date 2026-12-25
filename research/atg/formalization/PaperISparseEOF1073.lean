import PaperISparseDigits1073

/-! Real right-sentinel entry, zero-run walk, literal label state and
post-one blank check on the original sparse table. -/
namespace PaperI.SparseEOF1073
open PaperI.Native PaperI.SparseEnumeration1072 PaperI.SparseCounterCode1072
open PaperI.NativeSATTape PaperI.NativeSATCarry
open ATG.PaperII.PCMCounter
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem eof_start (s J:Nat)(F:Bits)(T:Nat)(a:Bits):
    step .search (some (nativeCode s J)) F
      (cfg T scanState (F.length+1) 1 (tapeWord T a) [])=
      cfg T 30 (F.length+1) 1 (tapeWord T a) []:=by
  have h:=tick s J F T scanState (F.length+1) 1 a (by unfold scanState q;omega)
  rw [input_at_end] at h
  have hw: (tapeWord T a).getD 1 0≤2:=by have hg:=tape_good T a 1;omega
  have ha:(spec s J).action scanState 3 ((tapeWord T a).getD 1 0)=⟨30,1,(tapeWord T a).getD 1 0,1,0⟩:=by
    change capAction J _=_
    unfold rawAction scanState
    simp only [show ¬(25:Nat)=0 by decide,show ¬(25:Nat)≤16 by decide,
      show ¬(25:Nat)=17 by decide,show ¬(25:Nat)<22 by decide,show ¬(25:Nat)=22 by decide,
      show ¬(25:Nat)=24 by decide,if_false,if_true]
    have hw':(tapeWord T a)[1]?.getD 0≤2:=by simpa only [List.getD_eq_getElem?_getD] using hw
    apply cap_exact <;>simp [q] <;>omega
  rw [ha] at h
  simpa [moveInput,moveHead,appendAction,set_same] using h

theorem zero_action (s J k:Nat)(hk:k<J+2)(i:Nat):
    (spec s J).action (30+k) i 1=⟨30+k+1,1,1,2,0⟩:=by
  change capAction J (rawAction s J (30+k) i 1)=_
  unfold rawAction
  have hst:30+k<checkBase J:=by unfold checkBase;omega
  have hnext:30+k+1<checkBase J:=by unfold checkBase;omega
  simp only [show 30+k≠0 by omega,show ¬30+k≤16 by omega,show 30+k≠17 by omega,
    show ¬30+k<22 by omega,show 30+k≠22 by omega,show 30+k≠24 by omega,
    show 30+k≠scanState by unfold scanState;omega,
    show 30+k≠carryState by unfold carryState;omega,
    show 30+k≠rewindState by unfold rewindState;omega,if_false,
    show 30≤30+k ∧ 30+k<checkBase J by omega,if_true,hnext]
  apply cap_exact <;>simp [q] <;>omega

theorem one_action (s J k:Nat)(hk:k≤J+2)(i:Nat):
    (spec s J).action (30+k) i 2=⟨checkBase J+k,1,2,2,0⟩:=by
  change capAction J (rawAction s J (30+k) i 2)=_
  unfold rawAction
  have hst:30+k<checkBase J:=by unfold checkBase;omega
  simp only [show 30+k≠0 by omega,show ¬30+k≤16 by omega,show 30+k≠17 by omega,
    show ¬30+k<22 by omega,show 30+k≠22 by omega,show 30+k≠24 by omega,
    show 30+k≠scanState by unfold scanState;omega,
    show 30+k≠carryState by unfold carryState;omega,
    show 30+k≠rewindState by unfold rewindState;omega,if_false,
    show 30≤30+k ∧ 30+k<checkBase J by omega,if_true,
    show ¬(2:Nat)=1 by decide,show 30+k-30=k by omega]
  apply cap_exact <;>simp [q,checkBase] <;>omega

theorem label_action (s J k i w:Nat)(hk:k≤J+2)(hw:w<3):
    (spec s J).action (checkBase J+k) i w=
      ⟨termState J (if w=0∧3≤k then D s (sparseWord (k-2)) else false),1,w,1,0⟩:=by
  change capAction J (rawAction s J (checkBase J+k) i w)=_
  have hst:checkBase J+k<q J:=by unfold checkBase q;omega
  unfold rawAction
  simp only [show checkBase J+k≠0 by unfold checkBase;omega,
    show ¬checkBase J+k≤16 by unfold checkBase;omega,
    show checkBase J+k≠17 by unfold checkBase;omega,
    show ¬checkBase J+k<22 by unfold checkBase;omega,
    show checkBase J+k≠22 by unfold checkBase;omega,
    show checkBase J+k≠24 by unfold checkBase;omega,
    show checkBase J+k≠scanState by unfold checkBase scanState;omega,
    show checkBase J+k≠carryState by unfold checkBase carryState;omega,
    show checkBase J+k≠rewindState by unfold checkBase rewindState;omega,
    show ¬(30≤checkBase J+k∧checkBase J+k<checkBase J) by omega,
    show checkBase J≤checkBase J+k∧checkBase J+k<q J by omega,
    if_false,if_true,show checkBase J+k-checkBase J=k by omega]
  by_cases h:w=0∧3≤k
  · rw [if_pos h,if_pos h]
    apply cap_exact <;>simp [termState] <;>first | omega | (split <;>omega)
  · rw [if_neg h,if_neg h]
    change capAction J (reject J w)=_
    simp [reject,termState,capAction,show w≤2 by omega]

theorem zero_walk (s J:Nat)(F:Bits)(T:Nat)(a:Bits)(m:Nat)
    (hm:m≤J+2)(hz:∀ k<m,k<a.length ∧ a.getD k false=false):
    iter (step .search (some (nativeCode s J)) F)
      (cfg T 30 (F.length+1) 1 (tapeWord T a) []) m=
      cfg T (30+m) (F.length+1) (m+1) (tapeWord T a) []:=by
  induction m with
  | zero=>rfl
  | succ m ih=>
    rw [iter_add,ih (by omega) (fun k hk=>hz k (by omega))]
    have he:=tick s J F T (30+m) (F.length+1) (m+1) a (by unfold q;omega)
    have hz':=(hz m (by omega))
    rw [tape_bit _ _ _ hz'.1,hz'.2] at he
    change (_ = _) at he
    have ha:=zero_action s J m (by omega) (inputSymbol F (F.length+1))
    change (spec s J).action (30+m) (inputSymbol F (F.length+1)) (digit false)=_ at ha
    rw [ha] at he
    have hr:(tapeWord T a).getD (m+1) 0=1:=by rw [tape_bit _ _ _ hz'.1,hz'.2];rfl
    have hset:(tapeWord T a).set (m+1) 1=tapeWord T a:=by
      calc
        _ = (tapeWord T a).set (m+1) ((tapeWord T a).getD (m+1) 0) := congrArg (fun z=>(tapeWord T a).set (m+1) z) hr.symm
        _ = _ := set_same _ _
    simpa [hset,iter,moveInput,moveHead,appendAction,set_same,Nat.add_assoc] using he

theorem label_walk (s J:Nat)(F:Bits)(T k:Nat)(r:Bits)(hk:k≤J+2):
    let a:=List.replicate k false++true::r
    iter (step .search (some (nativeCode s J)) F)
      (cfg T scanState (F.length+1) 1 (tapeWord T a) []) (k+3)=
      cfg T (termState J (if r=[]∧3≤k then D s (sparseWord (k-2)) else false))
        (F.length+1) (k+2) (tapeWord T a) []:=by
  dsimp only
  let a:=List.replicate k false++true::r
  change iter _ (cfg T scanState (F.length+1) 1 (tapeWord T a) []) (k+3)=_
  have h0:iter (step .search (some (nativeCode s J)) F)
      (cfg T scanState (F.length+1) 1 (tapeWord T a) []) 1=
      cfg T 30 (F.length+1) 1 (tapeWord T a) []:=by simpa [iter] using eof_start s J F T a
  have hz:∀ j<k,j<a.length∧a.getD j false=false:=by
    intro j hj
    refine ⟨by simp [a];omega,?_⟩
    have hl:j<(List.replicate k false).length:=by simpa using hj
    simp only [a,List.getD_eq_getElem?_getD,List.getElem?_append_left hl,List.getElem?_replicate,if_pos hj]
    rfl
  rw [show k+3=1+(k+1+1) by omega,iter_add,h0,iter_add,iter_add,zero_walk s J F T a k hk hz]
  have ht:=tick s J F T (30+k) (F.length+1) (k+1) a (by unfold q;omega)
  have hread:(tapeWord T a).getD (k+1) 0=2:=by
    dsimp [a]
    simpa [digit,bitNat] using tape_read_append T (List.replicate k false) r true
  rw [hread,one_action s J k hk] at ht
  have h1:iter (step .search (some (nativeCode s J)) F)
      (cfg T (30+k) (F.length+1) (k+1) (tapeWord T a) []) 1=
      cfg T (checkBase J+k) (F.length+1) (k+2) (tapeWord T a) []:=by
    have hs:(tapeWord T a).set (k+1) 2=tapeWord T a:=by rw [←hread,set_same]
    simpa [iter,moveInput,moveHead,appendAction,hs,Nat.add_assoc] using ht
  rw [h1]
  have h2:=tick s J F T (checkBase J+k) (F.length+1) (k+2) a (by unfold checkBase q;omega)
  let w:=(tapeWord T a).getD (k+2) 0
  rw [label_action s J k _ _ hk (tape_good _ _ _)] at h2
  have hw:w=0↔r=[]:=by
    cases r with
    | nil=>
      have he:a.length=k+1:=by simp [a]
      have hh:=tape_end T a (k+1) (by omega)
      simpa [w] using hh
    | cons b r=>
      have hl:k+2≤a.length:=by simp [a]
      have hp:=tape_positive T a (k+2) (by omega) hl
      change (tapeWord T a).getD (k+2) 0=0↔b::r=[]
      constructor
      · intro h;omega
      · intro h;contradiction
  have h2':step .search (some (nativeCode s J)) F (cfg T (checkBase J+k) (F.length+1) (k+2) (tapeWord T a) [])=
      cfg T (termState J (if w=0∧3≤k then D s (sparseWord (k-2)) else false)) (F.length+1) (k+2) (tapeWord T a) []:=by
    simpa [moveInput,moveHead,set_same,appendAction,w] using h2
  have hv:(if w=0∧3≤k then D s (sparseWord (k-2)) else false)=(if r=[]∧3≤k then D s (sparseWord (k-2)) else false):=by
    simp only [hw]
  rw [hv] at h2'
  simpa [iter,a] using h2'

#print axioms eof_start
#print axioms zero_action
#print axioms one_action
#print axioms label_action
#print axioms zero_walk
#print axioms label_walk
end
end PaperI.SparseEOF1073
