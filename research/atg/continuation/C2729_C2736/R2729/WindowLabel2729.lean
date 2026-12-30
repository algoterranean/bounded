import PaperIIConePack
namespace R2729
open ATG.PaperII

/-- Literal historical raw tuple includes the chosen public length.
This cannot identify equal raw C/x fields at different lengths. -/
def rawLabel (n:Nat) (C x:Word) : Word :=
  ConePack.encode [List.replicate n true,C,x]

theorem rawLabel_length (n:Nat) (C x:Word) :
    (rawLabel n C x).length=2*(n+C.length+x.length)+7 := by
  simp [rawLabel,ConePack.encode_exact,Nat.add_assoc]

theorem rawLabel_injective {n m:Nat} {C D x y:Word}
    (h:rawLabel n C x=rawLabel m D y) : n=m ∧ C=D ∧ x=y := by
  have he:=ConePack.encode_injective h
  simp only [List.cons.injEq] at he
  exact ⟨by simpa using congrArg List.length he.1,he.2.1,he.2.2.1⟩

def capacity (N A B:Nat):Nat := 2*(2*N^A+B)+7

theorem rawLabel_bound (N A B n:Nat) (C x:Word) (hn:n≤N^A)
    (hC:C.length≤B) (hx:x.length=n) :
    (rawLabel n C x).length≤capacity N A B := by
  rw [rawLabel_length,hx,capacity]
  omega

/-- Fixed physical width twice L. First L bits are unary length with zero
padding, last L bits the entire historical length-delimited tuple. -/
def header (L:Nat) (w:Word):Word :=
  List.replicate w.length true++List.replicate (L-w.length) false

def fixedPad (L:Nat) (w:Word):Word :=
  header L w ++ (w++List.replicate (L-w.length) false)

theorem header_length (L:Nat) (w:Word) (h:w.length≤L) :
    (header L w).length=L := by simp [header]; omega

theorem fixedPad_length (L:Nat) (w:Word) (h:w.length≤L) :
    (fixedPad L w).length=2*L := by
  simp [fixedPad,header_length L w h]
  omega

theorem header_count (L:Nat) (w:Word) : (header L w).count true=w.length := by
  simp [header,List.count_append,List.count_replicate]

theorem fixedPad_recover (L:Nat) (w:Word) (h:w.length≤L) :
    ((fixedPad L w).drop L).take (((fixedPad L w).take L).count true)=w := by
  have hh:=header_length L w h
  have ht : (fixedPad L w).take L=header L w := by
    unfold fixedPad
    exact (congrArg (fun k => (header L w ++ (w++List.replicate (L-w.length) false)).take k) hh).symm.trans List.take_left
  have hd : (fixedPad L w).drop L=w++List.replicate (L-w.length) false := by
    unfold fixedPad
    exact (congrArg (fun k => (header L w ++ (w++List.replicate (L-w.length) false)).drop k) hh).symm.trans List.drop_left
  rw [ht,hd,header_count,List.take_left]

theorem fixedPad_inj {L:Nat}{u v:Word} (hu:u.length≤L) (hv:v.length≤L)
    (h:fixedPad L u=fixedPad L v) : u=v := by
  have he:=congrArg (fun w:Word=>(w.drop L).take ((w.take L).count true)) h
  change ((fixedPad L u).drop L).take (((fixedPad L u).take L).count true) = ((fixedPad L v).drop L).take (((fixedPad L v).take L).count true) at he
  rwa [fixedPad_recover L u hu,fixedPad_recover L v hv] at he

def windowLabel (N A B n:Nat) (C x:Word):Word :=
  fixedPad (capacity N A B) (rawLabel n C x)

theorem windowLabel_length (N A B n:Nat) (C x:Word) (hn:n≤N^A)
    (hC:C.length≤B) (hx:x.length=n) :
    (windowLabel N A B n C x).length=2*capacity N A B :=
  fixedPad_length _ _ (rawLabel_bound N A B n C x hn hC hx)

theorem windowLabel_inj (N A B:Nat) {n m:Nat} {C D x y:Word}
    (hn:n≤N^A) (hm:m≤N^A) (hC:C.length≤B) (hD:D.length≤B)
    (hx:x.length=n) (hy:y.length=m)
    (h:windowLabel N A B n C x=windowLabel N A B m D y) :
    n=m ∧ C=D ∧ x=y :=
  rawLabel_injective (fixedPad_inj (rawLabel_bound N A B n C x hn hC hx)
    (rawLabel_bound N A B m D y hm hD hy) h)

#print axioms rawLabel_length
#print axioms rawLabel_injective
#print axioms rawLabel_bound
#print axioms header_length
#print axioms fixedPad_length
#print axioms header_count
#print axioms fixedPad_recover
#print axioms fixedPad_inj
#print axioms windowLabel_length
#print axioms windowLabel_inj
end R2729
