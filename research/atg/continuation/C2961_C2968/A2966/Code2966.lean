import LinearReverse2926
namespace A2966
open PaperI.Native ATG.PaperII.Loader A2926
open PNP.TM
open ATG.PaperII (Word)

abbrev Quad (n:Nat) := Transition n × Transition n × Transition n × Transition n
def quadOf {n:Nat} (M:TM n) (q:Fin n) : Quad n :=
  (M.transition q .zero,M.transition q .one,M.transition q .blank,M.transition q .mark)
def quadBits {n:Nat} (r:Quad n) : Word :=
  denseRow r.1++denseRow r.2.1++denseRow r.2.2.1++denseRow r.2.2.2
def quadWidth (n:Nat):Nat := 4*(width n+4)

theorem denseRow_len {n:Nat} (r:Transition n) : (denseRow r).length=width n+4 := by
  simp [denseRow,beBits_length]

theorem quadBits_len {n:Nat} (r:Quad n) : (quadBits r).length=quadWidth n := by
  simp [quadBits,denseRow_len,quadWidth];omega

def readQuad (n:Nat) (w:Word) : Option (Quad n) := do
  let r:=width n+4
  if w.length≠quadWidth n then none else
  let a ← decodeDenseRow n (w.take r)
  let b ← decodeDenseRow n ((w.drop r).take r)
  let c ← decodeDenseRow n ((w.drop (2*r)).take r)
  let d ← decodeDenseRow n ((w.drop (3*r)).take r)
  pure (a,b,c,d)

theorem readQuad_exact {n:Nat} (r:Quad n) : readQuad n (quadBits r)=some r := by
  rcases r with ⟨a,b,c,d⟩
  let A:=denseRow a
  let B:=denseRow b
  let C:=denseRow c
  let D:=denseRow d
  let k:=width n+4
  have ha:A.length=k:=denseRow_len _
  have hb:B.length=k:=denseRow_len _
  have hc:C.length=k:=denseRow_len _
  have hd:D.length=k:=denseRow_len _
  change readQuad n (((A++B)++C)++D)=some (a,b,c,d)
  have h0:(A++B++C++D).take k=A:=by
    rw [List.append_assoc,List.append_assoc,←ha];exact List.take_left
  have hd1:(A++B++C++D).drop k=B++C++D:=by
    rw [List.append_assoc,List.append_assoc,←ha]; simp
  have hd2:(A++B++C++D).drop (2*k)=C++D:=by
    rw [show 2*k=k+k by omega,←List.drop_drop,hd1,List.append_assoc,←hb];simp
  have hd3:(A++B++C++D).drop (3*k)=D:=by
    rw [show 3*k=2*k+k by omega,←List.drop_drop,hd2,←hc];simp
  have hlen:(A++B++C++D).length=quadWidth n:=by simp [ha,hb,hc,hd,k,quadWidth];omega
  unfold readQuad
  change (if (A++B++C++D).length≠quadWidth n then none else _) = _
  rw [hlen,if_neg (by simp)]
  change (decodeDenseRow n ((A++B++C++D).take k)).bind _ = _
  rw [h0,hd1,hd2,hd3]
  rw [show (B++C++D).take k=B by rw [List.append_assoc,←hb];exact List.take_left]
  rw [show (C++D).take k=C by rw [←hc];exact List.take_left]
  rw [show D.take k=D by rw [←hd];simp]
  simp only [A,B,C,D,denseRow_roundtrip,Option.bind_some,Option.pure_def]
  rfl

def decodeQuads (n:Nat):Nat→Word→Option (List (Quad n))
| 0,w => if w=[] then some [] else none
| k+1,w => do
    let r ← readQuad n (w.take (quadWidth n))
    let rs ← decodeQuads n k (w.drop (quadWidth n))
    pure (r::rs)

theorem decodeQuads_exact (n:Nat) (rs:List (Quad n)) :
    decodeQuads n rs.length (blocks quadBits rs)=some rs := by
  induction rs with
  | nil=>rfl
  | cons a rs ih=>
    change decodeQuads n (rs.length+1) (quadBits a++blocks quadBits rs)=_
    rw [decodeQuads]
    have htake:(quadBits a++blocks quadBits rs).take (quadWidth n)=quadBits a:=by
      rw [←quadBits_len a]; exact List.take_left
    have hdrop:(quadBits a++blocks quadBits rs).drop (quadWidth n)=blocks quadBits rs:=by
      rw [←quadBits_len a]; exact List.drop_left
    simp only [htake,hdrop,readQuad_exact,ih,Option.pure_def]
    rfl

def selectQuad {n:Nat} (r:Quad n) : Symbol→Transition n
| .zero=>r.1 | .one=>r.2.1 | .blank=>r.2.2.1 | .mark=>r.2.2.2

def defaultQuad (n:Nat) : Quad n :=
  let r:Transition n:=⟨.halted .reject,.blank,.stay⟩
  (r,r,r,r)
def tableTM {n:Nat} (start:Fin n) (rs:List (Quad n)) : TM n :=
  ⟨fun q a=>selectQuad (rs.getD q.val (defaultQuad n)) a,start⟩

theorem tableTM_exact {n:Nat} (M:TM n) :
    tableTM M.start ((List.finRange n).map (quadOf M))=M := by
  cases M with
  | mk tr s =>
    unfold tableTM
    congr 1
    funext q a
    change selectQuad (((List.finRange n).map (quadOf {transition:=tr,start:=s})).getD q.val (defaultQuad n)) a=tr q a
    have h : ((List.finRange n).map (quadOf {transition:=tr,start:=s})).getD q.val (defaultQuad n)=quadOf {transition:=tr,start:=s} q := by
      have hi:q.val<((List.finRange n).map (quadOf {transition:=tr,start:=s})).length:=by simp [q.isLt]
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
      simp [List.getElem_map]
    rw [h]
    cases a <;> rfl

def serialize {n:Nat} (M:TM n):Word :=
  mark (List.replicate n true ++ [false] ++ beBits (width n) M.start.val ++
    blocks quadBits ((List.finRange n).map (quadOf M)))

def parse (w:Word):Option (Sigma TM) := do
  let raw ← unmark w
  let (n,body) ← header raw
  let v := beValue (body.take (width n))
  if hs:v<n then
    let rs ← decodeQuads n n (body.drop (width n))
    if body.length≠width n+quadWidth n*n then none else
    some ⟨n,tableTM ⟨v,hs⟩ rs⟩
  else none

theorem serialize_parse {n:Nat} (M:TM n) : parse (serialize M)=some ⟨n,M⟩ := by
  let a:=beBits (width n) M.start.val
  let rs:=(List.finRange n).map (quadOf M)
  let b:=blocks quadBits rs
  have ha:a.length=width n:=beBits_length _ _
  have hs:M.start.val<2^(width n):=by have h:=width_bound n;have hm:=M.start.isLt;omega
  have htake:(a++b).take (width n)=a:=by rw [←ha];exact List.take_left
  have hdrop:(a++b).drop (width n)=b:=by rw [←ha];exact List.drop_left
  have hb:b.length=quadWidth n*n:=by
    rw [blocks_length _ _ _ (fun x _=>quadBits_len x)]
    simp [rs,Nat.mul_comm]
  have hr:rs.length=n:=by simp [rs]
  have hv:beValue a=M.start.val:=beBits_value _ _ hs
  have hdecode:decodeQuads n n b=some rs:=by simpa only [hr] using (decodeQuads_exact n rs)
  have hh:header (List.replicate n true ++ [false] ++ a ++ b)=some (n,a++b):=by
    simpa only [List.append_assoc,List.singleton_append] using header_write n (a++b)
  have hlen:(a++b).length=width n+quadWidth n*n:=by simp [ha,hb]
  unfold parse serialize
  change (unmark (mark (List.replicate n true++[false]++a++b))).bind _=_
  rw [unmark_mark]
  have hh' := header_write n (a++b)
  change (header (List.replicate n true++[false]++a++b)).bind _=_
  rw [hh]
  simp only [Option.bind]
  rw [htake,hv,dif_pos M.start.isLt,hdrop,hdecode]
  simp only [Bind.bind,Option.bind,hlen,ne_eq,not_true_eq_false,if_false]
  change some (⟨n,tableTM M.start rs⟩ : Sigma TM)=some ⟨n,M⟩
  rw [show tableTM M.start rs=M from tableTM_exact M]

#print axioms readQuad_exact
#print axioms decodeQuads_exact
#print axioms tableTM_exact
#print axioms serialize_parse
end A2966
