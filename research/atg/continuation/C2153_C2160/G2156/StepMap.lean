import G2156base
namespace ATG.G2156
open ATG.PaperI.Native
set_option maxHeartbeats 6000000

-- Exact extracted historical Config/Row, no alternative tape primitive.
structure Scratch where
 h0 : Nat
 h1 : Nat
 h2 : Nat
 h3 : Nat
 c0 : List Nat
 c1 : List Nat
 c2 : List Nat
 c3 : List Nat
 deriving DecidableEq

def act (r:Row) (j:Nat):Nat:=r.actions.getD j (if j<5 then 0 else 1)
def nwrite (r:Row) (j:Nat):Nat:=r.actions.getD j 0
def nmove (r:Row) (j:Nat):Nat:=r.actions.getD j 1
def scStep (s:Scratch) (r:Row):Scratch:=
 ⟨moveHead s.h0 (nmove r 6),moveHead s.h1 (nmove r 7),moveHead s.h2 (nmove r 8),moveHead s.h3 (nmove r 9),
  s.c0.set s.h0 (nwrite r 0),s.c1.set s.h1 (nwrite r 1),s.c2.set s.h2 (nwrite r 2),s.c3.set s.h3 (nwrite r 3)⟩

def cfgSource (s ih oh:Nat) (x:Scratch) (out:List Nat):Config :=
 ⟨s,ih,[x.h0,x.h1,x.h2,x.h3,oh],[x.c0,x.c1,x.c2,x.c3,out],[]⟩

def cfgWrapper (s ih oh:Nat) (x:Scratch) (out:List Nat):Config :=
 ⟨s,ih,[oh,x.h0,x.h1,x.h2,x.h3],[out,x.c0,x.c1,x.c2,x.c3],[]⟩

def mappedFirst (d:Nat) (r:Row) (write move:Nat):Row :=
 ⟨d,[write,nwrite r 0,nwrite r 1,nwrite r 2,nwrite r 3,
     nmove r 5,move,nmove r 6,nmove r 7,nmove r 8,nmove r 9]⟩

def mappedSecond (d v:Nat) (x:Scratch):Row :=
 ⟨d,[v,x.c0.getD x.h0 0,x.c1.getD x.h1 0,x.c2.getD x.h2 0,x.c3.getD x.h3 0,
   1,2,1,1,1,1]⟩

theorem source_apply (F:Bits) (s ih oh:Nat) (x:Scratch) (out:List Nat) (r:Row):
 applyRow .decision F (cfgSource s ih oh x out) r =
 cfgSource r.dest (moveInput F.length ih (nmove r 5)) (moveHead oh (nmove r 10))
  (scStep x r) (out.set oh (nwrite r 4)) := rfl

theorem mapped_first_apply (F:Bits) (s ih oh d w m:Nat) (x:Scratch) (out:List Nat) (r:Row):
 applyRow .decision F (cfgWrapper s ih oh x out) (mappedFirst d r w m)=
 cfgWrapper d (moveInput F.length ih (nmove r 5)) (moveHead oh m)
  (scStep x r) (out.set oh w) := rfl

theorem set_self_getD (xs:List Nat) (h:Nat):xs.set h (xs.getD h 0)=xs := by
 induction xs generalizing h with
 | nil=>simp
 | cons a as ih=>
   cases h with
   | zero=>rfl
   | succ h=>
     change a::as.set h (as.getD h 0)=a::as
     rw[ih]

theorem input_stay (F:Bits) (h:Nat) (hh:h≤F.length+1):moveInput F.length h 1=h := by
 simp[moveInput,moveHead,Nat.min_eq_right hh]

theorem mapped_second_apply (F:Bits) (s ih oh d v:Nat) (x:Scratch) (out:List Nat) (hh:ih≤F.length+1):
 applyRow .decision F (cfgWrapper s ih oh x out) (mappedSecond d v x)=
 cfgWrapper d ih (oh+1) x (out.set oh v) := by
 change cfgWrapper d (moveInput F.length ih 1) (moveHead oh 2)
   ⟨moveHead x.h0 1,moveHead x.h1 1,moveHead x.h2 1,moveHead x.h3 1,
   x.c0.set x.h0 (x.c0.getD x.h0 0),x.c1.set x.h1 (x.c1.getD x.h1 0),
   x.c2.set x.h2 (x.c2.getD x.h2 0),x.c3.set x.h3 (x.c3.getD x.h3 0)⟩ (out.set oh v)=_
 rw[input_stay _ _ hh]
 rw[set_self_getD,set_self_getD,set_self_getD,set_self_getD]
 cases x <;> simp[moveHead]

-- Physical output encoding uses two cells per emitted trit. Prefix
-- markers are the historical D1994 pair (2,1), right marker later (2,2).
def pairs (vs:List Nat):List Nat := (vs.map fun v=>[1,v]).flatten
def leftPair (vs:List Nat):List Nat := [2,1]++pairs vs

theorem pairs_length (vs:List Nat):(pairs vs).length=2*vs.length := by
 induction vs with
 | nil=>rfl
 | cons v vs ih=>simp[pairs] at *;omega

theorem pairs_append (a b:List Nat):pairs (a++b)=pairs a++pairs b := by
 simp[pairs,List.map_append,List.flatten_append]

theorem leftPair_length (vs:List Nat):(leftPair vs).length=2+2*vs.length := by
 simp[leftPair,pairs_length];omega

theorem leftPair_append (vs:List Nat) (v:Nat):leftPair (vs++[v])=leftPair vs++[1,v] := by
 simp[leftPair,pairs_append,pairs,List.append_assoc]

theorem set_at_prefix (pre tail:List Nat) (x v:Nat):
 (pre++x::tail).set pre.length v=pre++v::tail := by
 induction pre with
 | nil=>rfl
 | cons a as ih=>simp[ih,List.set]

theorem getD_at_prefix (pre tail:List Nat) (x:Nat):
 (pre++x::tail).getD pre.length 0=x := by
 induction pre with
 | nil=>rfl
 | cons a as ih=>simp[ih]

theorem source_scan (s ih:Nat) (x:Scratch) (out rest:List Nat):
 scannedWork .decision (cfgSource s ih out.length x (out++0::rest))=
 [x.c0.getD x.h0 0,x.c1.getD x.h1 0,x.c2.getD x.h2 0,x.c3.getD x.h3 0,0] := by
 change [x.c0.getD x.h0 0,x.c1.getD x.h1 0,x.c2.getD x.h2 0,x.c3.getD x.h3 0,
         (out++0::rest).getD out.length 0]=_
 rw[getD_at_prefix]

theorem wrapper_scan (s ih:Nat) (x:Scratch) (out rest:List Nat):
 scannedWork .decision (cfgWrapper s ih (leftPair out).length x (leftPair out++0::rest))=
 [0,x.c0.getD x.h0 0,x.c1.getD x.h1 0,x.c2.getD x.h2 0,x.c3.getD x.h3 0] := by
 change [(leftPair out++0::rest).getD (leftPair out).length 0,
 x.c0.getD x.h0 0,x.c1.getD x.h1 0,x.c2.getD x.h2 0,x.c3.getD x.h3 0]=_
 rw[getD_at_prefix]

-- Actual old native row, actual physical wrapper row, same four
-- scratch updates. A stay preserves both output tapes exactly.
theorem pre_stay (F:Bits) (ss ps ih d:Nat) (x:Scratch) (out a b:List Nat) (r:Row)
 (hm:nmove r 10=1) (hw:nwrite r 4=0):
 (applyRow .decision F (cfgSource ss ih out.length x (out++0::a)) r =
    cfgSource r.dest (moveInput F.length ih (nmove r 5)) out.length (scStep x r) (out++0::a)) ∧
 (applyRow .decision F (cfgWrapper ps ih (leftPair out).length x (leftPair out++0::b)) (mappedFirst d r 0 1)=
    cfgWrapper d (moveInput F.length ih (nmove r 5)) (leftPair out).length (scStep x r) (leftPair out++0::b)) := by
 constructor
 · rw[source_apply,hm,hw,set_at_prefix];simp[moveHead]
 · rw[mapped_first_apply,set_at_prefix];simp[moveHead]

-- Actual emit uses two physical wrapper rows: mapped first does all
-- old scratch/input actions once; second changes only output tape.
theorem pre_emit (F:Bits) (ss ps ih md d:Nat) (x:Scratch) (out a b:List Nat) (r:Row)
 (hm:nmove r 10=2):
 (applyRow .decision F (cfgSource ss ih out.length x (out++0::a)) r =
  cfgSource r.dest (moveInput F.length ih (nmove r 5)) (out++[nwrite r 4]).length
     (scStep x r) ((out++[nwrite r 4])++a)) ∧
 (applyRow .decision F
   (applyRow .decision F (cfgWrapper ps ih (leftPair out).length x (leftPair out++0::0::b)) (mappedFirst md r 1 2))
   (mappedSecond d (nwrite r 4) (scStep x r)) =
  cfgWrapper d (moveInput F.length ih (nmove r 5)) (leftPair (out++[nwrite r 4])).length
     (scStep x r) (leftPair (out++[nwrite r 4])++b)) := by
 constructor
 · rw[source_apply,hm,set_at_prefix]
   simp[moveHead,List.append_assoc]
 · rw[mapped_first_apply,set_at_prefix]
   have hb:moveInput F.length ih (nmove r 5)≤F.length+1:=Nat.min_le_left _ _
   rw[mapped_second_apply _ _ _ _ _ _ _ _ hb]
   rw[leftPair_append]
   have h:(leftPair out++[1]).length=moveHead (leftPair out).length 2:=by
     simp[moveHead]
   rw[←h]
   rw[show leftPair out++1::0::b=(leftPair out++[1])++0::b by simp[List.append_assoc]]
   rw[set_at_prefix]
   simp[List.append_assoc]

-- Literal row-table map. This expresses what the actual G2148
-- state-numbering compiler has to produce, at historical rowIndex
-- with exactly the rotated five scanned trits.
def scratchScan (x:Scratch):List Nat :=
 [x.c0.getD x.h0 0,x.c1.getD x.h1 0,x.c2.getD x.h2 0,x.c3.getD x.h3 0]

def lookup (C:Code) (s a:Nat) (w:List Nat):Row :=
 C.rows.getD (rowIndex .decision s a w) (defaultRow C.q)

def SourceRule (P:Code) (ss a:Nat) (x:Scratch):Row :=
 lookup P ss a (scratchScan x++[0])

def GoodScratch (x:Scratch):Prop:=∀ v∈scratchScan x,v<3

def Emitted (P:Code) (route:Nat→Nat) (b d:Nat):Prop:=
 ∃ s<P.q,∃ a<4,∃ x:Scratch, GoodScratch x ∧
   let r:=SourceRule P s a x
   nmove r 10=2 ∧ b=nwrite r 4 ∧ d=route r.dest

structure RowMap (P W:Code) (pre route:Nat→Nat) (out2:Nat→Nat→Nat):Prop where
 preLive : ∀ s<P.q,pre s<W.q
 outLive : ∀ b d,Emitted P route b d→out2 b d<W.q
 routeBound : ∀ d≤P.q+1,route d≤W.q+1
 oldDest : ∀ s<P.q,∀ a<4,∀ x:Scratch, GoodScratch x→(SourceRule P s a x).dest≤P.q+1
 oldOutput : ∀ s<P.q,∀ a<4,∀ x:Scratch, GoodScratch x→
   let r:=SourceRule P s a x
   (nmove r 10=1 ∧ nwrite r 4=0) ∨ (nmove r 10=2 ∧ 0<nwrite r 4 ∧ nwrite r 4<3)
 preTable : ∀ s<P.q,∀ a<4,∀ x:Scratch, GoodScratch x→
   let r:=SourceRule P s a x
   let d:=route r.dest
   lookup W (pre s) a (0::scratchScan x)=
     if nmove r 10=2 then mappedFirst (out2 (nwrite r 4) d) r 1 2
     else mappedFirst d r 0 1
 outTable : ∀ b d,Emitted P route b d→∀ a<4,∀ x:Scratch, GoodScratch x→
   lookup W (out2 b d) a (0::scratchScan x)=mappedSecond d b x

theorem input_lt4 (F:Bits) (h:Nat):inputSymbol F h<4 := by
 unfold inputSymbol
 split
 · decide
 · split
   · cases F.getD (h-1) false <;> decide
   · decide

theorem source_rule_eq (P:Code) (F:Bits) (ss ih:Nat) (x:Scratch) (out tail:List Nat):
 actualRule .decision P F (cfgSource ss ih out.length x (out++0::tail))=
 SourceRule P ss (inputSymbol F ih) x := by
 unfold actualRule SourceRule lookup scratchScan
 rw[source_scan]
 rfl

theorem wrapper_rule_eq (W:Code) (F:Bits) (s ih:Nat) (x:Scratch) (out tail:List Nat):
 actualRule .decision W F (cfgWrapper s ih (leftPair out).length x (leftPair out++0::tail))=
 lookup W s (inputSymbol F ih) (0::scratchScan x) := by
 unfold actualRule lookup scratchScan
 rw[wrapper_scan]
 rfl

theorem wrapper_rule_mid (W:Code) (F:Bits) (s ih:Nat) (x:Scratch) (out tail:List Nat):
 actualRule .decision W F (cfgWrapper s ih (out.length) x (out++0::tail))=
 lookup W s (inputSymbol F ih) (0::scratchScan x) := by
 unfold actualRule lookup scratchScan
 change W.rows.getD (rowIndex .decision s (inputSymbol F ih)
  [(out++0::tail).getD out.length 0,x.c0.getD x.h0 0,x.c1.getD x.h1 0,x.c2.getD x.h2 0,x.c3.getD x.h3 0]) _=_
 rw[getD_at_prefix]

theorem step_live_actual (C:Code) (F:Bits) (c:Config) (h:c.state<C.q):
 step .decision (some C) F c=applyRow .decision F c (actualRule .decision C F c) := by simp[step,h]

-- Universal actual step on each original source live row, with
-- matched one/two literal wrapper rows from the genuine table property.
theorem native_stay_step (P W:Code) (pre route:Nat→Nat) (out2:Nat→Nat→Nat)
 (hmap:RowMap P W pre route out2)
 (F:Bits) (ss ih:Nat) (x:Scratch) (out a b:List Nat) (hLive:ss<P.q)
 (hg:GoodScratch x)
 (r:Row) (hr:r=SourceRule P ss (inputSymbol F ih) x)
 (hm:nmove r 10=1) (hwr:nwrite r 4=0):
 step .decision (some P) F (cfgSource ss ih out.length x (out++0::a)) =
    cfgSource r.dest (moveInput F.length ih (nmove r 5)) out.length (scStep x r) (out++0::a) ∧
 step .decision (some W) F (cfgWrapper (pre ss) ih (leftPair out).length x (leftPair out++0::b)) =
    cfgWrapper (route r.dest) (moveInput F.length ih (nmove r 5)) (leftPair out).length (scStep x r) (leftPair out++0::b) := by
 have hpre:=hmap.preLive ss hLive
 have ha:=input_lt4 F ih
 have htab:=hmap.preTable ss hLive _ ha x hg
 change lookup W (pre ss) (inputSymbol F ih) (0::scratchScan x)=
   (if nmove (SourceRule P ss (inputSymbol F ih) x) 10=2 then _ else _) at htab
 rw[←hr,if_neg (by omega:nmove r 10≠2)] at htab
 have hs:=step_live_actual P F (cfgSource ss ih out.length x (out++0::a)) hLive
 rw[source_rule_eq,←hr] at hs
 have hw:=step_live_actual W F (cfgWrapper (pre ss) ih (leftPair out).length x (leftPair out++0::b)) hpre
 rw[wrapper_rule_eq,htab] at hw
 exact ⟨hs.trans (pre_stay F ss (pre ss) ih (route r.dest) x out a b r hm hwr).1,
   hw.trans (pre_stay F ss (pre ss) ih (route r.dest) x out a b r hm hwr).2⟩

theorem native_emit_step (P W:Code) (pre route:Nat→Nat) (out2:Nat→Nat→Nat)
 (hmap:RowMap P W pre route out2)
 (F:Bits) (ss ih:Nat) (x:Scratch) (out a b:List Nat) (hLive:ss<P.q)
 (hg:GoodScratch x)
 (r:Row) (hr:r=SourceRule P ss (inputSymbol F ih) x)
 (hm:nmove r 10=2) (hv1:0<nwrite r 4) (hv2:nwrite r 4<3)
 (hgn:GoodScratch (scStep x r)):
 step .decision (some P) F (cfgSource ss ih out.length x (out++0::a))=
  cfgSource r.dest (moveInput F.length ih (nmove r 5)) (out++[nwrite r 4]).length
    (scStep x r) ((out++[nwrite r 4])++a) ∧
 step .decision (some W) F (step .decision (some W) F (cfgWrapper (pre ss) ih (leftPair out).length x (leftPair out++0::0::b)))=
  cfgWrapper (route r.dest) (moveInput F.length ih (nmove r 5)) (leftPair (out++[nwrite r 4])).length
    (scStep x r) (leftPair (out++[nwrite r 4])++b) := by
 let d:=route r.dest
 let md:=out2 (nwrite r 4) d
 let nh:=moveInput F.length ih (nmove r 5)
 let nx:=scStep x r
 have ha:=input_lt4 F ih
 have hpre:=hmap.preLive ss hLive
 have hdest:d≤W.q+1:=hmap.routeBound r.dest (by rw[hr];exact hmap.oldDest ss hLive _ ha x hg)
 have he:Emitted P route (nwrite r 4) d:=by
   refine ⟨ss,hLive,inputSymbol F ih,ha,x,hg,?_⟩
   rw[←hr];exact ⟨hm,rfl,rfl⟩
 have hmd:md<W.q:=hmap.outLive _ _ he
 have htab:=hmap.preTable ss hLive _ ha x hg
 change lookup W (pre ss) (inputSymbol F ih) (0::scratchScan x)=
   (if nmove (SourceRule P ss (inputSymbol F ih) x) 10=2 then _ else _) at htab
 rw[←hr,if_pos hm] at htab
 have hs:=step_live_actual P F (cfgSource ss ih out.length x (out++0::a)) hLive
 rw[source_rule_eq,←hr] at hs
 have hw:=step_live_actual W F (cfgWrapper (pre ss) ih (leftPair out).length x (leftPair out++0::0::b)) hpre
 rw[wrapper_rule_eq,htab,mapped_first_apply,set_at_prefix] at hw
 have hlen:(leftPair out++[1]).length=moveHead (leftPair out).length 2:=by simp[moveHead]
 rw[←hlen,show leftPair out++1::0::b=(leftPair out++[1])++0::b by simp[List.append_assoc]] at hw
 have hmid:=step_live_actual W F (cfgWrapper md nh (leftPair out++[1]).length nx ((leftPair out++[1])++0::b)) hmd
 have htab2:=hmap.outTable _ d he (inputSymbol F nh) (input_lt4 F nh) nx hgn
 rw[wrapper_rule_mid,htab2] at hmid
 have hnh:nh≤F.length+1:=Nat.min_le_left _ _
 rw[mapped_second_apply _ _ _ _ _ _ _ _ hnh,set_at_prefix] at hmid
 constructor
 · exact hs.trans (pre_emit F ss (pre ss) ih md d x out a b r hm).1
 · rw[hw]
   refine hmid.trans ?_
   simp only[leftPair_append,List.length_append,List.length_cons,List.length_nil,List.append_assoc]
   congr 1

-- Source-to-target scratch reset. These are literal one-head read,
-- write and move loops, using actual historical moveHead/List.set.
def seekSentinel : Nat→List Nat→Nat→Option (Nat×Nat)
 | 0,_,_=>none
 | k+1,c,h=>
   if c.getD h 0=2 then some (h,0)
   else (seekSentinel k c (moveHead h 2)).map (fun (j,t)=>(j,t+1))

def eraseLeft : Nat→List Nat→Nat→Option (List Nat×Nat×Nat)
 | 0,_,_=>none
 | k+1,c,h=>
   if c.getD h 0=2 then some (c.set h 0,h,1)
   else (eraseLeft k (c.set h 0) (moveHead h 0)).map (fun (z,j,t)=>(z,j,t+1))

theorem seekSentinel_exact (pre mid tail:List Nat) (h:∀ x∈mid,x<2):
 seekSentinel (mid.length+1) (pre++mid++2::tail) pre.length=
   some (pre.length+mid.length,mid.length) := by
 induction mid generalizing pre with
 | nil=>
   simp only[List.append_nil,List.length_nil,seekSentinel,getD_at_prefix,if_true,Nat.add_zero]
 | cons a as ih=>
   have ha:=h a (by simp)
   have h':∀ x∈as,x<2:=fun x hx=>h x (by simp[hx])
   change (if (pre++(a::as)++2::tail).getD pre.length 0=2 then some (pre.length,0) else (seekSentinel (as.length+1) (pre++(a::as)++2::tail) (moveHead pre.length 2)).map (fun (j,t)=>(j,t+1)))=some (pre.length+(as.length+1),as.length+1)
   have he:(pre++(a::as)++2::tail).getD pre.length 0=a:=by
     rw[List.append_assoc];exact getD_at_prefix pre (as++2::tail) a
   rw[he,if_neg (by omega:a≠2)]
   have hp:(pre++[a]).length=moveHead pre.length 2:=by simp[moveHead]
   rw[←hp]
   rw[show pre++(a::as)++2::tail=(pre++[a])++as++2::tail by simp[List.append_assoc]]
   rw[ih _ h']
   simp
   omega

theorem replicate_tail (n:Nat) (tail:List Nat):List.replicate n 0++0::tail=List.replicate (n+1) 0++tail := by
 induction n with
 | zero=>rfl
 | succ n ih=>simp[List.replicate_succ,ih]

theorem eraseLeft_exact (rev tail:List Nat) (h:∀ x∈rev,x<2):
 eraseLeft (rev.length+1) ((2::rev.reverse)++tail) rev.length=
    some (List.replicate (rev.length+1) 0++tail,0,rev.length+1) := by
 induction rev generalizing tail with
 | nil=>rfl
 | cons a rev ih=>
   have ha:=h a (by simp)
   have h':∀ x∈rev,x<2:=fun x hx=>h x (by simp[hx])
   simp only[List.reverse_cons,List.length_cons]
   change (if ((2::(rev.reverse++[a]))++tail).getD (rev.length+1) 0=2 then some (((2::(rev.reverse++[a]))++tail).set (rev.length+1) 0,rev.length+1,1) else (eraseLeft (rev.length+1) (((2::(rev.reverse++[a]))++tail).set (rev.length+1) 0) (moveHead (rev.length+1) 0)).map (fun (z,j,t)=>(z,j,t+1)))=_
   let pre:=2::rev.reverse
   have he:pre.length=rev.length+1:=by simp[pre]
   have hc:(2::(rev.reverse++[a]))++tail=pre++a::tail:=by simp[pre,List.append_assoc]
   rw[hc,←he,getD_at_prefix,if_neg (by omega:a≠2),set_at_prefix]
   rw[show moveHead pre.length 0=rev.length by simp[moveHead,he]]
   rw[show pre++0::tail=(2::rev.reverse)++(0::tail) by rfl]
   rw[he,ih _ h']
   simp only[Option.map_some,replicate_tail]

def clearScratch (R:Nat) (c:List Nat) (h:Nat):Option (List Nat×Nat×Nat) :=
 match seekSentinel (R+1) c h with
 | none=>none
 | some (j,k)=>
   (eraseLeft (R+1) (c.set j 0) (moveHead j 0)).map (fun (z,i,l)=>(z,i,l+k+1))

-- Tight bound when beginning at known interior prefix or right marker.
def clearPaid (pre mid tail:List Nat):Option (List Nat×Nat×Nat) :=
 let c:=(2::pre)++mid++2::tail
 let R:=pre.length+mid.length+1
 match seekSentinel (mid.length+1) c (pre.length+1) with
 | none=>none
 | some (j,k)=>
   (eraseLeft R (c.set j 0) (moveHead j 0)).map (fun (z,i,l)=>(z,i,l+k+1))

theorem clearPaid_exact (pre mid tail:List Nat)
 (hp:∀ x∈pre,x<2) (hm:∀ x∈mid,x<2):
 clearPaid pre mid tail=
   some (List.replicate (pre.length+mid.length+2) 0++tail,0,
     (pre.length+mid.length+1)+mid.length+1) := by
 have hdata:∀ x∈(pre++mid).reverse,x<2:=by
   intro x hx
   have hh: x∈pre++mid:=by simpa only[List.mem_reverse] using hx
   rcases List.mem_append.mp hh with hh|hh
   · exact hp x hh
   · exact hm x hh
 have hs:=seekSentinel_exact (2::pre) mid tail hm
 simp only[List.length_cons] at hs
 unfold clearPaid
 dsimp only
 rw[hs]
 dsimp only
 have hindex:((2::pre)++mid).length=pre.length+1+mid.length:=by simp;omega
 rw[←hindex,set_at_prefix]
 have he:moveHead ((2::pre)++mid).length 0=pre.length+mid.length:=by simp[moveHead]
 rw[he]
 have hh:=eraseLeft_exact (pre++mid).reverse (0::tail) hdata
 simp only[List.length_reverse,List.reverse_reverse,List.length_append] at hh
 change (eraseLeft (pre.length+mid.length+1) (((2::pre)++mid)++0::tail)
   (pre.length+mid.length)).map _=_
 rw[show ((2::pre)++mid)++0::tail=(2::(pre++mid))++0::tail by rfl,hh]
 simp only[Option.map_some,replicate_tail]

theorem clearPaid_linear (pre mid:List Nat):
 (pre.length+mid.length+1)+mid.length+1≤2*(pre.length+mid.length+2) := by omega

-- Exact D1994 paired virtual-input tape including both physical wall
-- pairs. At even head 2h the next two physical cells decode precisely
-- to historical Native.inputSymbol, not merely an equisatisfiable CNF.
def wireBody (F:Bits):List Nat:=pairs (F.map fun b=>bitNat b+1)
def sealedWire (F:Bits) (tail:List Nat):List Nat:=[2,1]++wireBody F++[2,2]++tail

def decodePair (a b:Nat):Nat:=
 if a=2 then (if b=1 then 0 else 3) else (if b=1 then 1 else 2)

theorem wireBody_length (F:Bits):(wireBody F).length=2*F.length := by
 simp[wireBody,pairs_length]

theorem body_pair (F:Bits) (tail:List Nat) (j:Nat) (hj:j<F.length):
 (wireBody F++tail).getD (2*j) 0=1 ∧
 (wireBody F++tail).getD (2*j+1) 0=bitNat (F.getD j false)+1 := by
 induction F generalizing j with
 | nil=>simp at hj
 | cons a as ih=>
   cases j with
   | zero=>exact ⟨rfl,rfl⟩
   | succ j=>
     have h':j<as.length:=by simpa using hj
     obtain ⟨h1,h2⟩:=ih j h'
     change (1::(bitNat a+1)::(wireBody as++tail)).getD (2*(j+1)) 0=1 ∧
       (1::(bitNat a+1)::(wireBody as++tail)).getD (2*(j+1)+1) 0=bitNat (as.getD j false)+1
     rw[show 2*(j+1)=2*j+1+1 by omega]
     exact ⟨h1,h2⟩

theorem paired_read_actual (F:Bits) (tail:List Nat) (h:Nat) (hh:h≤F.length+1):
 decodePair ((sealedWire F tail).getD (2*h) 0) ((sealedWire F tail).getD (2*h+1) 0)=inputSymbol F h := by
 cases h with
 | zero=>rfl
 | succ j=>
   by_cases hj:j<F.length
   · obtain ⟨h1,h2⟩:=body_pair F ([2,2]++tail) j hj
     have he:j+1≤F.length:=by omega
     change decodePair ((2::1::(wireBody F++[2,2]++tail)).getD (2*(j+1)) 0)
       ((2::1::(wireBody F++[2,2]++tail)).getD (2*(j+1)+1) 0)=_
     rw[show 2*(j+1)=2*j+1+1 by omega]
     change decodePair ((wireBody F++[2,2]++tail).getD (2*j) 0) ((wireBody F++[2,2]++tail).getD (2*j+1) 0)=_
     rw[List.append_assoc,h1,h2]
     unfold inputSymbol
     rw[if_neg (by omega:j+1≠0),if_pos he]
     simp only[Nat.add_sub_cancel]
     cases hb:F.getD j false <;> rfl
   · have he:j=F.length:=by omega
     subst j
     have h1:(wireBody F++[2,2]++tail).getD (2*F.length) 0=2:=by
       rw[←wireBody_length]
       simpa only[List.append_assoc] using getD_at_prefix (wireBody F) (2::tail) 2
     have h2:(wireBody F++[2,2]++tail).getD (2*F.length+1) 0=2:=by
       rw[←wireBody_length]
       have he:(wireBody F++[2]).length=(wireBody F).length+1:=by simp
       rw[←he]
       rw[show wireBody F++[2,2]++tail=(wireBody F++[2])++2::tail by simp[List.append_assoc]]
       exact getD_at_prefix (wireBody F++[2]) tail 2
     change decodePair ((2::1::(wireBody F++[2,2]++tail)).getD (2*(F.length+1)) 0)
       ((2::1::(wireBody F++[2,2]++tail)).getD (2*(F.length+1)+1) 0)=_
     rw[show 2*(F.length+1)=2*F.length+1+1 by omega]
     change decodePair ((wireBody F++[2,2]++tail).getD (2*F.length) 0)
       ((wireBody F++[2,2]++tail).getD (2*F.length+1) 0)=_
     rw[h1,h2]
     unfold inputSymbol
     rw[if_neg (by omega:F.length+1≠0),if_neg (by omega:¬F.length+1≤F.length)]
     rfl

-- Packed backend's literal five initial trits, for the two virtual
-- blank work tapes both at virtual origin. Exact writes into paid
-- blank scratch tape with arbitrary unchanged suffix.
def init5 (tail:List Nat):List Nat :=
 ((((([0,0,0,0,0]++tail).set 0 2).set 1 0).set 2 2).set 3 0).set 4 2
theorem init5_exact (tail:List Nat):init5 tail=[2,0,2,0,2]++tail := rfl

def preRowCost (r:Row):Nat:=if nmove r 10=2 then 2 else 1
def preCost (rs:List Row):Nat:=(rs.map preRowCost).sum
theorem preCost_bound (rs:List Row):preCost rs≤2*rs.length := by
 induction rs with
 | nil=>exact Nat.le_refl _
 | cons r rs ih=>
   have hc:preRowCost r≤2:=by unfold preRowCost;split <;> omega
   change preRowCost r+preCost rs≤2*(rs.length+1)
   omega

-- No exponent depending on represented code size or degree is used in
-- the actual wrapper-runtime majorant. Assumed fixed A,C are standard
-- costs of canonicalizer and target simulation; this algebra is separate
-- from proving their global historical transition-table clock.
theorem phase_budget (n T P S A C:Nat)
 (hp:P≤A*(n+2)^3)
 (hs:S≤2*P+40*(n+2)+C*(T+1)^2):
 S≤(2*A+40+C)*(n+T+2)^3 := by
 let H:=n+T+2
 have hn:n+2≤H:=by dsimp[H];omega
 have ht:T+1≤H:=by dsimp[H];omega
 have hH:0<H:=by dsimp[H];omega
 have hp':P≤A*H^3:=Nat.le_trans hp (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 3))
 have ht':(T+1)^2≤H^3:=Nat.le_trans (Nat.pow_le_pow_left ht 2) (Nat.pow_le_pow_right hH (by decide))
 have hn':n+2≤H^3:=by
   have hh:H^1≤H^3:=Nat.pow_le_pow_right hH (by decide)
   exact Nat.le_trans hn (by simpa using hh)
 have h:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hp') (Nat.mul_le_mul_left 40 hn')) (Nat.mul_le_mul_left C ht')
 apply Nat.le_trans hs
 apply Nat.le_trans h
 change 2*(A*H^3)+40*H^3+C*H^3≤(2*A+40+C)*H^3
 simp[Nat.add_mul,Nat.mul_assoc]

-- Original concrete G2004 rectangular trace shape (five work tapes),
-- plus its original one-hot clock length. Both polynomial in explicit
-- represented state count, raw length, elapsed and unary degree.
def qShape (q n t:Nat):Nat:=(q+2)*width q+(t+1)*(q+2+n+2+15*(t+1))+1
theorem qShape_poly (q n t:Nat):
 qShape q n t≤22*(q+n+t+4)^2 := by
 let H:=q+n+t+4
 have hq:q+2≤H:=by dsimp[H];omega
 have ht:t+1≤H:=by dsimp[H];omega
 have hw:width q≤H:=by
   have h:=Nat.log2_le_self (q+1)
   unfold width
   dsimp[H]
   omega
 have hr:q+2+n+2+15*(t+1)≤16*H:=by dsimp[H];omega
 have h1:=Nat.mul_le_mul hq hw
 have h2:=Nat.mul_le_mul ht hr
 have hh:1≤H*H:=by
   apply Nat.mul_pos <;> dsimp[H] <;> omega
 unfold qShape
 change (q+2)*width q+(t+1)*(q+2+n+2+15*(t+1))+1≤22*H^2
 rw[Nat.pow_two]
 rw[show H*(16*H)=16*(H*H) by ac_rfl] at h2
 omega

theorem clockShape_poly (t d:Nat):(d+1)*(t+1)+1≤2*(t+d+2)^2 := by
 let H:=t+d+2
 have h1:d+1≤H:=by dsimp[H];omega
 have h2:t+1≤H:=by dsimp[H];omega
 have h:=Nat.mul_le_mul h1 h2
 have hh:1≤H*H:=by apply Nat.mul_pos <;> dsimp[H] <;> omega
 change (d+1)*(t+1)+1≤2*H^2
 rw[Nat.pow_two]
 omega

#print axioms preCost_bound
#print axioms phase_budget
#print axioms qShape_poly
#print axioms clockShape_poly
#print axioms wireBody_length
#print axioms body_pair
#print axioms paired_read_actual
#print axioms init5_exact
#print axioms seekSentinel_exact
#print axioms eraseLeft_exact
#print axioms clearPaid_exact
#print axioms clearPaid_linear
#print axioms step_live_actual
#print axioms input_lt4
#print axioms source_rule_eq
#print axioms wrapper_rule_eq
#print axioms wrapper_rule_mid
#print axioms native_stay_step
#print axioms native_emit_step
#print axioms source_apply
#print axioms mapped_first_apply
#print axioms set_self_getD
#print axioms mapped_second_apply
#print axioms pairs_length
#print axioms leftPair_append
#print axioms set_at_prefix
#print axioms source_scan
#print axioms wrapper_scan
#print axioms pre_stay
#print axioms pre_emit
end ATG.G2156
