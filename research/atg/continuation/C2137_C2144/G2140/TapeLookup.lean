import G2140base
namespace ATG.G2140
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044 ATG.G2052 ATG.G2060 ATG.G2068 ATG.G2076 ATG.G2084 ATG.G2092 ATG.G2100 ATG.G2108 ATG.G2116 ATG.G2124 ATG.G2132 ATG.PaperII
noncomputable section
set_option maxHeartbeats 8000000

-- Exact finite paid tape zipper. Left tape is reversed; current cell
-- is the head of the right tape. Physical microsteps reject out-of-range
-- by fuel/paid invariant; default blank behavior is never needed here.
structure Tape where
 left:Word
 right:Word
 deriving DecidableEq

def Tape.read (a:Tape):Bool:=a.right.headD false
def Tape.rstep (a:Tape):Tape:=
 match a.right with
 | []=>a
 | b::bs=>⟨b::a.left,bs⟩
def Tape.lstep (a:Tape):Tape:=
 match a.left with
 | []=>a
 | b::bs=>⟨bs,b::a.right⟩

def walkR : Nat→Tape→Tape
 | 0,a=>a
 | n+1,a=>walkR n a.rstep
def walkL : Nat→Tape→Tape
 | 0,a=>a
 | n+1,a=>walkL n a.lstep

theorem walkR_exact (p rest left:Word):
 walkR p.length ⟨left,p++rest⟩=⟨p.reverse++left,rest⟩ := by
 induction p generalizing left with
 | nil=>rfl
 | cons b bs ih=>
   change walkR bs.length ⟨b::left,bs++rest⟩=⟨(b::bs).reverse++left,rest⟩
   rw[ih,List.reverse_cons,List.append_assoc]
   rfl

theorem walkL_exact (p left rest:Word):
 walkL p.length ⟨p++left,rest⟩=⟨left,p.reverse++rest⟩ := by
 induction p generalizing rest with
 | nil=>rfl
 | cons b bs ih=>
   change walkL bs.length ⟨bs++left,b::rest⟩=⟨left,(b::bs).reverse++rest⟩
   rw[ih,List.reverse_cons,List.append_assoc]
   rfl

-- Compare two paid tapes using one simultaneous R,R step per bit.
-- Retain one Boolean flag; both head moves occur even after mismatch.
structure Scan where
 good:Bool
 source:Tape
 target:Tape
 moves:Nat

def compareTape : Nat→Tape→Tape→Bool→Scan
 | 0,a,b,ok=>⟨ok,a,b,0⟩
 | n+1,a,b,ok=>
   let r:=compareTape n a.rstep b.rstep ((a.read==b.read)&&ok)
   ⟨r.good,r.source,r.target,r.moves+1⟩

theorem compareTape_exact (p q ar br al bl:Word) (h:p.length=q.length) (ok:Bool):
 compareTape p.length ⟨al,p++ar⟩ ⟨bl,q++br⟩ ok=
 ⟨(ATG.G2132.eqScan p q).1&&ok,⟨p.reverse++al,ar⟩,⟨q.reverse++bl,br⟩,p.length⟩ := by
 induction p generalizing q al bl ok with
 | nil=>cases q <;> simp_all[compareTape,ATG.G2132.eqScan]
 | cons a as ih=>
   cases q with
   | nil=>simp at h
   | cons b bs=>
     have h':as.length=bs.length:=by simpa using h
     change (let r:=compareTape as.length ⟨a::al,as++ar⟩ ⟨b::bl,bs++br⟩ ((a==b)&&ok)
       Scan.mk r.good r.source r.target (r.moves+1))=_
     rw[ih bs _ _ h']
     simp only[ATG.G2132.eqScan,List.reverse_cons,List.append_assoc,List.length_cons]
     cases a <;> cases b <;> cases ok <;> cases he:(ATG.G2132.eqScan as bs).1 <;> simp[he]

-- Actual compact-cache tape: first literal mask word of width s,
-- then four fixed-width W fields (tag, x, y, pivot). These correspond
-- exactly to G2132 BitRow, and mask and reference widths are separate.
def tailFields (W:Nat) (r:BitRow):Word :=
 serialFields W [r.tag,r.x,r.y,r.pivot]
def cacheTape (W:Nat) (rs:List BitRow):Word :=
 (rs.map (fun r=>r.mask++tailFields W r)).flatten

theorem tail_length (W:Nat) (r:BitRow):(tailFields W r).length=4*W := by
 rw[tailFields,serialFields_length]
 simp[Nat.mul_comm]
def maskFit (s:Nat) (rs:List BitRow):Prop:=∀ r∈rs,r.mask.length=s

theorem cache_length (s W:Nat) (rs:List BitRow) (h:maskFit s rs):
 (cacheTape W rs).length=(s+4*W)*rs.length := by
 induction rs with
 | nil=>rfl
 | cons r rs ih=>
   have hr:=h r (by simp)
   have hh:=ih (fun r hr=>h r (by simp[hr]))
   change (r.mask++tailFields W r++cacheTape W rs).length=(s+4*W)*(rs.length+1)
   rw[List.length_append,List.length_append,hr,tail_length,hh,Nat.mul_succ]
   omega

-- A row probe costs one dispatch; compare s cells with simultaneous
-- R,R; on mismatch rewind exactly s target cells and skip exactly 4W
-- source payload cells. Recurse from next record. Charge actual moves.
structure Lookup where
 answer:Option Nat
 charge:Nat
 steps:Nat
 source:Tape
 target:Tape

def seekTape (s W:Nat):Nat→Tape→Tape→Lookup
 | 0,a,b=>⟨none,0,0,a,b⟩
 | n+1,a,b=>
   let r:=compareTape s a b true
   if r.good then
     ⟨some 0,s+1,s+1,r.source,r.target⟩
   else
     let q:=seekTape s W n (walkR (4*W) r.source) (walkL s r.target)
     ⟨q.answer.map (·+1),q.charge+s+1,q.steps+(2*s+4*W+1),q.source,q.target⟩

-- One full paid physical cache lookup has exactly the old answer and
-- logical bit comparison charge, with real tape-head movement bound.
theorem seek_exact (s W:Nat) (rs:List BitRow) (m:Word) (hm:m.length=s)
 (hf:maskFit s rs) (al bl:Word):
 let a:=seekTape s W rs.length ⟨al,cacheTape W rs⟩ ⟨bl,m⟩
 a.answer=(findBits m rs).1 ∧ a.charge=(findBits m rs).2 ∧
 a.steps≤(2*s+4*W+1)*rs.length ∧
 a.steps≤(2*s+4*W+1)*a.charge := by
 induction rs generalizing al bl with
 | nil=>simp[seekTape,cacheTape,findBits]
 | cons r rs ih=>
   have hr:=hf r (by simp)
   have hrest:maskFit s rs:=fun r h=>hf r (by simp[h])
   have hlen:r.mask.length=m.length:=hr.trans hm.symm
   have hcmp:=compareTape_exact r.mask m (tailFields W r++cacheTape W rs) [] al bl hlen true
   rw[hr] at hcmp
   simp only[List.append_nil,Bool.and_true] at hcmp
   have hcache:cacheTape W (r::rs)=r.mask++(tailFields W r++cacheTape W rs):=by
     simp[cacheTape,List.append_assoc]
   have hcost: (ATG.G2132.eqScan r.mask m).2=s:=(eqScan_exact _ _ hlen).2.trans hr
   have hwalk:=walkR_exact (tailFields W r) (cacheTape W rs) (r.mask.reverse++al)
   rw[tail_length] at hwalk
   have hrew:=walkL_exact m.reverse bl []
   rw[List.length_reverse,hm,List.reverse_reverse,List.append_nil] at hrew
   simp only[List.length_cons,seekTape,hcache,hcmp,findBits,hcost]
   cases he:(ATG.G2132.eqScan r.mask m).1
   · simp only[he,Bool.false_eq_true,if_false,hwalk,hrew]
     obtain ⟨ha,hc,hs,ht⟩:=ih hrest ((tailFields W r).reverse ++ (r.mask.reverse++al)) bl
     refine ⟨?_,?_,?_,?_⟩
     · rw[ha]
     · rw[hc];omega
     · rw[Nat.mul_succ];omega
     · have hh:2*s+4*W+1≤(2*s+4*W+1)*(s+1):=by
         simpa using Nat.mul_le_mul_left (2*s+4*W+1) (by omega:1≤s+1)
       rw[Nat.mul_add,Nat.mul_add]
       rw[Nat.mul_add] at hh
       omega
   · simp only[he,if_pos rfl,if_true]
     refine ⟨True.intro,True.intro,?_,?_⟩
     · rw[Nat.mul_succ];omega
     · exact Nat.le_trans (by omega : s+1≤2*s+4*W+1) (by simpa using Nat.mul_le_mul_left (2*s+4*W+1) (by omega:1≤s+1))

-- Literal microprogram instruction set. No field-address oracle or
-- numeric equality. Each pulse reads current cells and changes heads
-- by at most one. Dispatch resets only the comparison flag.
inductive Pulse where
 | dispatch | cmp | srcR | targetL
 deriving DecidableEq

structure State where
 source:Tape
 target:Tape
 good:Bool
 deriving DecidableEq

def microstep (st:State):Pulse→State
 | .dispatch=>⟨st.source,st.target,true⟩
 | .cmp=>⟨st.source.rstep,st.target.rstep,(st.source.read==st.target.read)&&st.good⟩
 | .srcR=>⟨st.source.rstep,st.target,st.good⟩
 | .targetL=>⟨st.source,st.target.lstep,st.good⟩
def run (st:State) (ops:List Pulse):State:=ops.foldl microstep st

theorem run_append (st:State) (a b:List Pulse):
 run st (a++b)=run (run st a) b := by simp[run,List.foldl_append]

theorem run_cmp (n:Nat) (a b:Tape) (ok:Bool):
 let r:=compareTape n a b ok
 run ⟨a,b,ok⟩ (List.replicate n Pulse.cmp)=⟨r.source,r.target,r.good⟩ := by
 induction n generalizing a b ok with
 | zero=>rfl
 | succ n ih=>
   simp only[List.replicate_succ,run,List.foldl_cons,microstep,compareTape]
   exact ih _ _ _

theorem run_srcR (n:Nat) (a b:Tape) (ok:Bool):
 run ⟨a,b,ok⟩ (List.replicate n Pulse.srcR)=⟨walkR n a,b,ok⟩ := by
 induction n generalizing a with
 | zero=>rfl
 | succ n ih=>
   simp only[List.replicate_succ,run,List.foldl_cons,microstep,walkR]
   exact ih _

theorem run_targetL (n:Nat) (a b:Tape) (ok:Bool):
 run ⟨a,b,ok⟩ (List.replicate n Pulse.targetL)=⟨a,walkL n b,ok⟩ := by
 induction n generalizing b with
 | zero=>rfl
 | succ n ih=>
   simp only[List.replicate_succ,run,List.foldl_cons,microstep,walkL]
   exact ih _

-- Dynamic pulse list generated by the actual head-read branch. Every
-- miss emits the exact rewind/skip, a hit stops before any extra probe.
def seekScript (s W:Nat):Nat→Tape→Tape→List Pulse
 | 0,_,_=>[]
 | n+1,a,b=>
   let r:=compareTape s a b true
   let pre:=Pulse.dispatch::List.replicate s Pulse.cmp
   if r.good then pre
   else pre++List.replicate s Pulse.targetL++List.replicate (4*W) Pulse.srcR++
       seekScript s W n (walkR (4*W) r.source) (walkL s r.target)

theorem seekScript_length (s W n:Nat) (a b:Tape):
 (seekScript s W n a b).length=(seekTape s W n a b).steps := by
 induction n generalizing a b with
 | zero=>rfl
 | succ n ih=>
   simp only[seekScript,seekTape]
   split
   · simp
   · simp only[List.length_append,List.length_cons,List.length_replicate,ih]
     omega

theorem run_pre (s:Nat) (a b:Tape) (ok:Bool):
 let r:=compareTape s a b true
 run ⟨a,b,ok⟩ (Pulse.dispatch::List.replicate s Pulse.cmp)=⟨r.source,r.target,r.good⟩ := by
 simp only[run,List.foldl_cons,microstep]
 exact run_cmp _ _ _ _

theorem seekScript_replay (s W n:Nat) (a b:Tape) (ok:Bool):
 let st:=run ⟨a,b,ok⟩ (seekScript s W n a b)
 let r:=seekTape s W n a b
 st.source=r.source ∧ st.target=r.target := by
 induction n generalizing a b ok with
 | zero=>exact ⟨rfl,rfl⟩
 | succ n ih=>
   have hpre:=run_pre s a b ok
   simp only[seekScript,seekTape]
   split
   · rw[hpre]
     exact ⟨rfl,rfl⟩
   · simp only[run_append,hpre,run_targetL,run_srcR]
     exact ih _ _ _

-- Return both heads home, one physical directional move per cell.
-- Since neither tape is modified, the next actual compiler search can
-- start on the exact same cache image. Add a microstep srcL/targetR
-- only if needed for a full machine; here prove literal zipper restore.
theorem rewind_from_prefix (p left rest:Word):
 walkL p.length (walkR p.length ⟨left,p++rest⟩)=⟨left,p++rest⟩ := by
 rw[walkR_exact]
 have h:=walkL_exact p.reverse left rest
 rw[List.length_reverse,List.reverse_reverse] at h
 exact h

def dispatches : List Pulse→Nat
 | []=>0
 | .dispatch::ops=>1+dispatches ops
 | _::ops=>dispatches ops

theorem dispatches_append (a b:List Pulse):
 dispatches (a++b)=dispatches a+dispatches b := by
 induction a with
 | nil=>simp[dispatches]
 | cons a as ih=>cases a <;> simp[dispatches,ih,Nat.add_assoc]

theorem no_dispatches (n:Nat) (p:Pulse) (h:p≠Pulse.dispatch):
 dispatches (List.replicate n p)=0 := by
 induction n with
 | zero=>rfl
 | succ n ih=>cases p <;> simp_all[dispatches,List.replicate_succ]

theorem seek_dispatch_charge (s W n:Nat) (a b:Tape):
 (seekTape s W n a b).charge=(s+1)*dispatches (seekScript s W n a b) := by
 induction n generalizing a b with
 | zero=>rfl
 | succ n ih=>
   simp only[seekTape,seekScript]
   split
   · simp[dispatches,no_dispatches]
   · simp only[dispatches_append,dispatches,no_dispatches _ _ (by decide:Pulse.cmp≠Pulse.dispatch),
       no_dispatches _ _ (by decide:Pulse.targetL≠Pulse.dispatch),
       no_dispatches _ _ (by decide:Pulse.srcR≠Pulse.dispatch),ih,Nat.mul_add]
     omega

-- Actual physical address returned by an inspected row is recovered
-- from the count of dispatches. A hit is the last inspected row.
theorem seek_dispatch_answer (s W n:Nat) (a b:Tape) (ok:Bool):
 let ops:=seekScript s W n a b
 let st:=run ⟨a,b,ok⟩ ops
 (seekTape s W n a b).answer=
   if 0<dispatches ops && st.good then some (dispatches ops-1) else none := by
 induction n generalizing a b ok with
 | zero=>rfl
 | succ n ih=>
   have hpre:=run_pre s a b ok
   simp only[seekTape,seekScript]
   split
   · rename_i h
     simp only[dispatches,no_dispatches _ _ (by decide:Pulse.cmp≠Pulse.dispatch),hpre,h]
     rfl
   · rename_i h
     have hr:=ih (walkR (4*W) (compareTape s a b true).source)
       (walkL s (compareTape s a b true).target) (compareTape s a b true).good
     simp only[run_append,hpre,run_targetL,run_srcR,dispatches_append,dispatches,
       no_dispatches _ _ (by decide:Pulse.cmp≠Pulse.dispatch),
       no_dispatches _ _ (by decide:Pulse.targetL≠Pulse.dispatch),
       no_dispatches _ _ (by decide:Pulse.srcR≠Pulse.dispatch)]
     dsimp only at hr
     rw[hr]
     let ops:=seekScript s W n (walkR (4*W) (compareTape s a b true).source) (walkL s (compareTape s a b true).target)
     let st:=run ⟨walkR (4*W) (compareTape s a b true).source,walkL s (compareTape s a b true).target,(compareTape s a b true).good⟩ ops
     cases n with
     | zero=>
       have hz:(compareTape s a b true).good=false:=by cases he:(compareTape s a b true).good <;> simp_all
       simp[seekScript,dispatches,run,hz]
     | succ n=>
       have hn:0<dispatches ops:=by
         unfold ops
         simp only[seekScript]
         split
         · simp[dispatches] <;> omega
         · simp[dispatches_append,dispatches] <;> omega
       change (if 0<dispatches ops && st.good then some (dispatches ops-1) else none).map (·+1)=
          if 0<(1+0+0+0+dispatches ops) && st.good then some ((1+0+0+0+dispatches ops)-1) else none
       simp only[hn,decide_true,Bool.true_and,Nat.add_zero]
       have hh:0<1+dispatches ops:=by omega
       simp only[hh,decide_true,Bool.true_and]
       cases hs:st.good <;> simp[hs] <;> omega

-- Actual wire microprogram, address, cumulative lookup-bit charge and
-- step count simultaneously, with first comparison exact.
theorem physical_lookup_actual (s W:Nat) (rs:List BitRow) (m:Word) (hm:m.length=s) (hf:maskFit s rs):
 let a:Tape:=⟨[],cacheTape W rs⟩
 let b:Tape:=⟨[],m⟩
 let ops:=seekScript s W rs.length a b
 let st:=run ⟨a,b,true⟩ ops
 (if 0<dispatches ops && st.good then some (dispatches ops-1) else none)=(findBits m rs).1 ∧
 (s+1)*dispatches ops=(findBits m rs).2 ∧
 ops.length≤(2*s+4*W+1)*(findBits m rs).2 := by
 dsimp only
 have ⟨ha,hc,hstep,hcharge⟩:=seek_exact s W rs m hm hf [] []
 have haddr:=seek_dispatch_answer s W rs.length ⟨[],cacheTape W rs⟩ ⟨[],m⟩ true
 have hcnt:=seek_dispatch_charge s W rs.length ⟨[],cacheTape W rs⟩ ⟨[],m⟩
 dsimp only at ha hc hstep hcharge haddr
 refine ⟨haddr.symm.trans ha,hcnt.symm.trans hc,?_⟩
 rw[seekScript_length,←hc]
 exact hcharge

-- Direct dynamic execution; no precomputed seekScript is supplied.
-- Branch ONLY on actual microstep-produced good flag.
structure Exec where
 final:State
 probes:Nat
 ticks:Nat

def execSeek (s W:Nat):Nat→State→Exec
 | 0,st=>⟨st,0,0⟩
 | n+1,st=>
   let c:=run st (Pulse.dispatch::List.replicate s Pulse.cmp)
   if c.good then ⟨c,1,s+1⟩
   else
     let d:=run (run c (List.replicate s Pulse.targetL)) (List.replicate (4*W) Pulse.srcR)
     let q:=execSeek s W n d
     ⟨q.final,q.probes+1,q.ticks+(2*s+4*W+1)⟩

theorem execSeek_exact (s W n:Nat) (a b:Tape) (ok:Bool):
 let ops:=seekScript s W n a b
 let e:=execSeek s W n ⟨a,b,ok⟩
 e.final=run ⟨a,b,ok⟩ ops ∧ e.probes=dispatches ops ∧ e.ticks=ops.length := by
 induction n generalizing a b ok with
 | zero=>exact ⟨rfl,rfl,rfl⟩
 | succ n ih=>
   have hpre:=run_pre s a b ok
   simp only[execSeek,seekScript,hpre]
   split
   · simp[dispatches,no_dispatches,hpre]
   · simp only[run_targetL,run_srcR,run_append,hpre]
     obtain ⟨hf,hp,ht⟩:=ih (walkR (4*W) (compareTape s a b true).source)
       (walkL s (compareTape s a b true).target) (compareTape s a b true).good
     refine ⟨hf,?_,?_⟩
     · simp only[dispatches_append,dispatches,no_dispatches _ _ (by decide:Pulse.cmp≠Pulse.dispatch),
       no_dispatches _ _ (by decide:Pulse.targetL≠Pulse.dispatch),
       no_dispatches _ _ (by decide:Pulse.srcR≠Pulse.dispatch)]
       rw[hp];omega
     · simp only[List.length_append,List.length_cons,List.length_replicate]
       rw[ht];omega

theorem dynamic_physical_lookup (s W:Nat) (rs:List BitRow) (m:Word) (hm:m.length=s) (hf:maskFit s rs):
 let e:=execSeek s W rs.length ⟨⟨[],cacheTape W rs⟩,⟨[],m⟩,true⟩
 (if 0<e.probes && e.final.good then some (e.probes-1) else none)=(findBits m rs).1 ∧
 (s+1)*e.probes=(findBits m rs).2 ∧
 e.ticks≤(2*s+4*W+1)*(findBits m rs).2 := by
 obtain ⟨hf',hp,ht⟩:=execSeek_exact s W rs.length ⟨[],cacheTape W rs⟩ ⟨[],m⟩ true
 dsimp only at hf' hp ht ⊢
 rw[hf',hp,ht]
 exact physical_lookup_actual s W rs m hm hf

-- Exact drop-in answer and old logical charge but now a literal
-- physically executed lookup. The physical tick field is available
-- from the very same Exec object above.
def tapeFind (s W:Nat) (m:Word) (rs:List BitRow):Option Nat×Nat :=
 let e:=execSeek s W rs.length ⟨⟨[],cacheTape W rs⟩,⟨[],m⟩,true⟩
 ((if 0<e.probes && e.final.good then some (e.probes-1) else none),(s+1)*e.probes)

theorem tapeFind_exact (s W:Nat) (rs:List BitRow) (m:Word) (hm:m.length=s) (hf:maskFit s rs):
 tapeFind s W m rs=findBits m rs := by
 obtain ⟨ha,hb,_⟩:=dynamic_physical_lookup s W rs m hm hf
 exact Prod.ext ha hb

-- Both masks and actual old source fields fit, from exact G2132 encoding.
-- Thus any actual memo-store in a proved successful prefix is eligible
-- for this physical lookup replacement.
theorem enc_maskFit (s:Nat) (rs:List Row):maskFit s (encRows s rs) := by
 intro r h
 obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
 exact bitWord_length _ _

theorem actual_prefix_physical (s W m:Nat) (rs:List Row):
 tapeFind s W (maskWord s m) (encRows s rs)=findBits (maskWord s m) (encRows s rs) :=
 tapeFind_exact s W _ _ (bitWord_length _ _) (enc_maskFit _ _)

-- Re-run the actual G2132 traversal with a lookup interface. The
-- physical version below genuinely calls execSeek at every search.
abbrev Search := Word→List BitRow→Option Nat×Nat

def addWith (f:Search) (rs:List BitRow) (r:BitRow):BitMemo :=
 let q:=f r.mask rs
 match q.1 with
 | some i=>⟨rs,i,q.2⟩
 | none=>⟨rs++[r],rs.length,q.2⟩

def finishWith (f:Search) (r:BitRow) (a:BitTrace) (extraCalls extraExp extraCharge:Nat):BitTrace :=
 let b:=addWith f a.rows r
 ⟨b.rows,b.ref,a.calls+extraCalls+1,a.expanded+extraExp+1,a.charge+extraCharge+b.charge⟩

def visitWith (f:Search) (raw:List BitRow):Nat→Nat→List BitRow→Option BitTrace
 | 0,_,_=>none
 | k+1,j,rs=>
   if j<raw.length then
     let r:=raw.getD j default
     let q:=f r.mask rs
     match q.1 with
     | some i=>some ⟨rs,i,1,0,q.2⟩
     | none=>
       if r.tag=0 then
         let b:=addWith f rs ⟨r.mask,0,r.x,0,0⟩
         some ⟨b.rows,b.ref,1,1,q.2+b.charge⟩
       else if r.tag=1 then
         match visitWith f raw k r.x rs with
         | none=>none
         | some a=>
           match visitWith f raw k r.y a.rows with
           | none=>none
           | some b=>some (finishWith f ⟨r.mask,1,a.ref,b.ref,r.pivot⟩ b a.calls a.expanded (a.charge+q.2))
       else if r.tag=2 then
         match visitWith f raw k r.x rs with
         | none=>none
         | some a=>some (finishWith f ⟨r.mask,2,a.ref,0,0⟩ a 0 0 q.2)
       else none
   else none

theorem addWith_fit (s:Nat) (f:Search) (rs:List BitRow) (r:BitRow)
 (hs:maskFit s rs) (hr:r.mask.length=s):
 maskFit s (addWith f rs r).rows := by
 simp only[addWith]
 cases he:(f r.mask rs).1 with
 | some i=>exact hs
 | none=>
   intro x hx
   rcases List.mem_append.mp hx with hx|hx
   · exact hs x hx
   · simp at hx;subst x;exact hr

theorem finishWith_fit (s:Nat) (f:Search) (r:BitRow) (a:BitTrace) (c e q:Nat)
 (hs:maskFit s a.rows) (hr:r.mask.length=s):
 maskFit s (finishWith f r a c e q).rows :=
 addWith_fit s f a.rows r hs hr

theorem visitWith_fit (s:Nat) (f:Search) (raw rs:List BitRow) (fuel j:Nat) (out:BitTrace)
 (hf:maskFit s raw) (hs:maskFit s rs) (he:visitWith f raw fuel j rs=some out):
 maskFit s out.rows := by
 induction fuel generalizing rs j out with
 | zero=>simp[visitWith] at he
 | succ k ih=>
   simp only[visitWith] at he
   split at he
   · rename_i hj
     have hmem:raw.getD j default∈raw:=by
       rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];simp
     have hr:=hf _ hmem
     split at he
     · cases he;exact hs
     · split at he
       · cases he;exact addWith_fit s f rs _ hs hr
       · split at he
         · split at he
           · contradiction
           · rename_i a ha
             split at he
             · contradiction
             · rename_i b hb
               have hfa:=ih rs _ a hs ha
               have hfb:=ih a.rows _ b hfa hb
               cases he
               exact finishWith_fit s f _ b _ _ _ hfb hr
         · split at he
           · split at he
             · contradiction
             · rename_i a ha
               have hfa:=ih rs _ a hs ha
               cases he
               exact finishWith_fit s f _ a _ _ _ hfa hr
           · contradiction
   · contradiction

theorem addWith_eq (s:Nat) (f g:Search) (rs:List BitRow) (r:BitRow)
 (hfg:∀ m rs,m.length=s→maskFit s rs→f m rs=g m rs)
 (hs:maskFit s rs) (hr:r.mask.length=s):
 addWith f rs r=addWith g rs r := by rw[addWith,addWith,hfg _ _ hr hs]

theorem finishWith_eq (s:Nat) (f g:Search) (r:BitRow) (a:BitTrace) (c e q:Nat)
 (hfg:∀ m rs,m.length=s→maskFit s rs→f m rs=g m rs)
 (hs:maskFit s a.rows) (hr:r.mask.length=s):
 finishWith f r a c e q=finishWith g r a c e q := by
 rw[finishWith,finishWith,addWith_eq s f g _ _ hfg hs hr]

theorem visitWith_eq (s:Nat) (f g:Search) (raw rs:List BitRow) (fuel j:Nat)
 (hfg:∀ m rs,m.length=s→maskFit s rs→f m rs=g m rs)
 (hf:maskFit s raw) (hs:maskFit s rs):
 visitWith f raw fuel j rs=visitWith g raw fuel j rs := by
 induction fuel generalizing rs j with
 | zero=>rfl
 | succ k ih=>
   simp only[visitWith]
   split
   · rename_i hj
     have hmem:raw.getD j default∈raw:=by
       rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];simp
     have hr:=hf _ hmem
     rw[hfg _ _ hr hs]
     split
     · rfl
     · split
       · rw[addWith_eq s f g rs ⟨(raw.getD j default).mask,0,(raw.getD j default).x,0,0⟩ hfg hs hr]
       · split
         · have he:=ih rs (raw.getD j default).x hs
           rw[he]
           split
           · rfl
           · rename_i a ha
             have hfa:=visitWith_fit s g raw rs k _ a hf hs ha
             rw[ih a.rows (raw.getD j default).y hfa]
             split
             · rfl
             · rename_i b hb
               have hfb:=visitWith_fit s g raw a.rows k _ b hf hfa hb
               rw[finishWith_eq s f g ⟨(raw.getD j default).mask,1,a.ref,b.ref,(raw.getD j default).pivot⟩ b _ _ _ hfg hfb hr]
         · split
           · rw[ih rs (raw.getD j default).x hs]
             split
             · rfl
             · rename_i a ha
               have hfa:=visitWith_fit s g raw rs k _ a hf hs ha
               rw[finishWith_eq s f g ⟨(raw.getD j default).mask,2,a.ref,0,0⟩ a _ _ _ hfg hfa hr]
           · rfl
   · rfl

theorem visitWith_original (raw rs:List BitRow) (fuel j:Nat):
 visitWith findBits raw fuel j rs=visitBits raw fuel j rs := by
 induction fuel generalizing rs j with
 | zero=>rfl
 | succ k ih=>
   simp only[visitWith,visitBits,ih,addWith,bitAdd,finishWith,bitFinish]
   rfl

def goalsWith (f:Search) (raw:List BitRow) (rs:List BitRow):List Nat→Option BitGoals
 | []=>some ⟨rs,[],0,0,0⟩
 | j::js=>
   match visitWith f raw raw.length j rs with
   | none=>none
   | some a=>
     match goalsWith f raw a.rows js with
     | none=>none
     | some b=>some ⟨b.rows,a.ref::b.refs,a.calls+b.calls,a.expanded+b.expanded,a.charge+b.charge⟩

theorem goalsWith_eq (s:Nat) (f g:Search) (raw rs:List BitRow) (js:List Nat)
 (hfg:∀ m rs,m.length=s→maskFit s rs→f m rs=g m rs)
 (hf:maskFit s raw) (hs:maskFit s rs):
 goalsWith f raw rs js=goalsWith g raw rs js := by
 induction js generalizing rs with
 | nil=>rfl
 | cons j js ih=>
   simp only[goalsWith]
   rw[visitWith_eq s f g _ _ _ _ hfg hf hs]
   split
   · rfl
   · rename_i a ha
     have hfa:=visitWith_fit s g raw rs raw.length j a hf hs ha
     rw[ih a.rows hfa]

theorem goalsWith_original (raw rs:List BitRow) (js:List Nat):
 goalsWith findBits raw rs js=bitsGoals raw rs js := by
 induction js generalizing rs with
 | nil=>rfl
 | cons j js ih=>
   simp only[goalsWith,bitsGoals,visitWith_original,ih]
   rfl

theorem whole_physical_search_replace (s W:Nat) (raw rs:List BitRow) (js:List Nat)
 (hf:maskFit s raw) (hs:maskFit s rs):
 goalsWith (tapeFind s W) raw rs js=bitsGoals raw rs js := by
 rw[goalsWith_eq s (tapeFind s W) findBits raw rs js
   (fun m rs hm hf=>tapeFind_exact s W rs m hm hf) hf hs,goalsWith_original]

-- Full original accepted-wire theorem with every lookup implemented
-- by the dynamic physical microstep search (no logical shortcut).
theorem physical_compiler_accepted (L:NumLaws) (w bc lc gc cap:Nat)
 (bs:List Nat) (raw:List Row) (js:List Nat) (ks:CNF)
 (hbc:bc.size=bs.length) (hlc:lc.size=raw.length) (hgc:gc.size=ks.length) (hj:js.length=ks.length)
 (hb:∀ x∈bs,x<2^w.size) (hr:∀ x∈rowFields raw,x<2^w.size) (hg:∀ x∈goalFields js ks,x<2^w.size)
 (hcap:∀ x∈bs,x<2^cap)
 (hp:evalCode proofCode (a6 lc w (packFields w.size bs) bc (packFields w.size (rowFields raw)) cap)=1)
 (hq:evalCode goalCode (a5 gc w (packFields w.size (rowFields raw)) lc (packFields w.size (goalFields js ks)))=1):
 ∃ a:BitGoals,
 let s:=w.size
 let W:=budget s raw.length bs.length
 let nw:=carrier W
 let rs:=a.rows.map dec
 let wire:=maskWord (s*(5*raw.length)) (packFields s (rowFields raw))
 let goals:=maskWord (s*(2*ks.length)) (packFields s (goalFields js ks))
 goalsWith (tapeFind s W) (readBitRows s raw.length (readFields s (5*raw.length) wire)) []
    (readGoalRefs ks.length (readFields s (2*ks.length) goals))=some a ∧
 rs.length≤raw.length ∧ a.calls≤2*raw.length+ks.length ∧ a.expanded≤raw.length ∧
 a.charge≤((3*raw.length+ks.length)*((s+1)*raw.length)) ∧
 evalCode proofCode (a6 (carrier rs.length) nw (packFields W bs)
    (carrier bs.length) (packFields W (rowFields rs)) cap)=1 ∧
 evalCode goalCode (a5 (carrier ks.length) nw (packFields W (rowFields rs))
    (carrier rs.length) (packFields W (goalFields a.refs ks)))=1 := by
 dsimp only
 rw[whole_physical_search_replace]
 · exact actual_wire_compact L w bc lc gc cap bs raw js ks hbc hlc hgc hj hb hr hg hcap hp hq
 · rw[packetBitRows_exact _ _ hr]
   exact enc_maskFit _ _
 · simp[maskFit]

#print axioms addWith_fit
#print axioms finishWith_fit
#print axioms visitWith_fit
#print axioms addWith_eq
#print axioms finishWith_eq
#print axioms visitWith_eq
#print axioms visitWith_original
#print axioms goalsWith_eq
#print axioms goalsWith_original
#print axioms whole_physical_search_replace
#print axioms physical_compiler_accepted
#print axioms execSeek_exact
#print axioms dynamic_physical_lookup
#print axioms tapeFind_exact
#print axioms enc_maskFit
#print axioms actual_prefix_physical
#print axioms dispatches_append
#print axioms no_dispatches
#print axioms seek_dispatch_charge
#print axioms seek_dispatch_answer
#print axioms physical_lookup_actual
#print axioms run_append
#print axioms run_cmp
#print axioms run_srcR
#print axioms run_targetL
#print axioms seekScript_length
#print axioms run_pre
#print axioms seekScript_replay
#print axioms rewind_from_prefix
#print axioms walkR_exact
#print axioms walkL_exact
#print axioms compareTape_exact
#print axioms tail_length
#print axioms cache_length
#print axioms seek_exact
end
end ATG.G2140
