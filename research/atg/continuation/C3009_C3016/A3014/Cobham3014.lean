import BinaryPVFormation
namespace A3014
open ATG.BinaryPVFormation
set_option maxHeartbeats 1000000
noncomputable section

/-- Semantic Cobham formation as in Cook 1975: ordinary total numerical
functions, projections, binary successors, smash, composition, and
limited notation recursion with genuine mathematical bound.  This is
not an assumption that an arbitrary semantic FP symbol is represented. -/
inductive Cobham : {n:Nat}→(Args n→Nat)→Prop where
| zero (n:Nat):Cobham (fun _ : Args n=>0)
| proj {n:Nat}(i:Fin n):Cobham (fun x=>x i)
| even:Cobham (fun x:Args 1=>2*x 0)
| odd:Cobham (fun x:Args 1=>2*x 0+1)
| smash:Cobham (fun x:Args 2=>ATG.BinaryPVCut.smash (x 0) (x 1))
| comp {m n:Nat}{f:Args n→Nat}{g:Fin n→Args m→Nat}:
    Cobham f→(∀ i,Cobham (g i))→Cobham (fun x=>f (fun i=>g i x))
| limited {n:Nat}{f:Args (n+1)→Nat}{g:Args n→Nat}
    {h0 h1:Args (n+2)→Nat}{b:Args (n+1)→Nat}:
    Cobham g→Cobham h0→Cobham h1→Cobham b→
    (∀ x,f (push 0 x)=g x)→
    (∀ x y,0<y→f (push (2*y) x)=h0 (push (f (push y x)) (push y x)))→
    (∀ x y,f (push (2*y+1) x)=h1 (push (f (push y x)) (push y x)))→
    (∀ x y,f (push y x)≤b (push y x))→Cobham f

theorem bounded_rec_exact {n:Nat}{f:Args (n+1)→Nat}{g:Args n→Nat}
    {h0 h1:Args (n+2)→Nat}{b:Args (n+1)→Nat}
    (hbase:∀ x,f (push 0 x)=g x)
    (heven:∀ x y,0<y→f (push (2*y) x)=h0 (push (f (push y x)) (push y x)))
    (hodd:∀ x y,f (push (2*y+1) x)=h1 (push (f (push y x)) (push y x)))
    (hbound:∀ x y,f (push y x)≤b (push y x))
    (x:Args n)(y:Nat):
    recValue g h0 h1 b x y=f (push y x):=by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    by_cases hy:y=0
    · subst y
      rw [recValue_zero g h0 h1 b x (by rw [←hbase];exact hbound _ _),hbase]
    · have hlt:y/2<y:=by omega
      have hrec:=ih (y/2) hlt
      rw [recValue,dif_neg hy]
      dsimp only
      rw [hrec]
      split
      · rename_i hm
        have he:y=2*(y/2):=by omega
        have hp:0<y/2:=by omega
        have hstep:=heven x (y/2) hp
        rw [←he] at hstep
        rw [←hstep,capValue_eq (hbound x y)]
      · rename_i hm
        have he:y=2*(y/2)+1:=by omega
        have hstep:=hodd x (y/2)
        rw [←he] at hstep
        rw [←hstep,capValue_eq (hbound x y)]

theorem cobham_code {n:Nat}{f:Args n→Nat}(h:Cobham f):
    ∃ c:Code n,∀ x,evalCode c x=f x:=by
  induction h with
  | zero n=>exact ⟨.compose (.app .zero Fin.elim0),fun _=>rfl⟩
  | proj i=>exact ⟨.compose (.var i),fun _=>rfl⟩
  | even=>
    refine ⟨.compose (.app .add (fun _=>.var 0)),?_⟩
    intro x
    change x 0+x 0=2*x 0
    omega
  | odd=>
    refine ⟨.compose (.app .succ (fun _=>.app .add (fun _=>.var 0))),?_⟩
    intro x
    change x 0+x 0+1=2*x 0+1
    omega
  | smash=>exact ⟨.smash,fun _=>rfl⟩
  | @comp m n f g hf hg ihf ihg=>
    obtain ⟨F,hF⟩:=ihf
    let G:=fun i=>Classical.choose (ihg i)
    have hG:∀ i x,evalCode (G i) x=g i x:=fun i=>Classical.choose_spec (ihg i)
    refine ⟨.compose (.app F (fun i=>.app (G i) (fun j=>.var j))),?_⟩
    intro x
    change evalCode F (fun i=>evalCode (G i) x)=f (fun i=>g i x)
    rw [hF]
    congr 1
    funext i
    exact hG i x
  | @limited n f g h0 h1 b hg hh0 hh1 hb hz he ho hbound ig i0 i1 ib=>
    obtain ⟨G,hG⟩:=ig
    obtain ⟨H0,hH0⟩:=i0
    obtain ⟨H1,hH1⟩:=i1
    obtain ⟨B,hB⟩:=ib
    refine ⟨.notation G H0 H1 B,?_⟩
    intro x
    change recValue (evalCode G) (evalCode H0) (evalCode H1) (evalCode B) (tail x) (x 0)=f x
    rw [show evalCode G=g from funext hG,show evalCode H0=h0 from funext hH0,
        show evalCode H1=h1 from funext hH1,show evalCode B=b from funext hB,
        bounded_rec_exact hz he ho hbound]
    congr 1
    funext j
    cases j using Fin.cases <;> rfl

#print axioms bounded_rec_exact
#print axioms cobham_code
end
end A3014
