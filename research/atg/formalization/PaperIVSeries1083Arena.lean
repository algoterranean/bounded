import PaperIVSeries1082ReferenceFields
import PaperIVSeries1082WordMulPack

/-! A uniform rectangular arithmetic-gate witness arena, no unbounded
numeric lookup: each field or gate block is indexed by actual bit size. -/
namespace ATG.PaperIVSeries1083
open ATG.PaperIVSeries1082 ATG.PaperIVSeries1082.Word ATG.CanonicalStrings
open ATG.NonstandardArithmetic ATG.PaperIHorizonCut1072 Filter
noncomputable section
set_option maxHeartbeats 3000000

inductive GateKind | add | mul | divmod
  deriving Inhabited
structure Gate where
  kind : GateKind
  x : Nat
  y : Nat
  z : Nat
  remainder : Nat
  deriving Inhabited

def gateRows (k:Nat):Nat:=3*k+3
def gateBase (k fieldCount g:Nat):Nat:=fieldCount+g*gateRows k
def bitsAt (F:List Nat)(i:Nat):Nat→Bool := fun j=>(F.getD i 0).testBit j

def localRow (k:Nat)(F:List Nat)(g:Gate)(r j:Nat):Bool :=
  let x:=bitsAt F g.x
  let y:=bitsAt F g.y
  let q:=bitsAt F g.z
  let rem:=bitsAt F g.remainder
  let prod:=fun i=>(value k q*value k y).testBit i
  match g.kind with
  | .mul=>mulRow k x y (r+2) j
  | .add=>if r=0 then carry x y j else false
  | .divmod=>if r=0 then prod j else if r<3*k+2 then mulRow k q y (r+1) j
    else carry prod rem j

def arenaRows (k:Nat)(F:List Nat)(G:List Gate):Nat:=F.length+G.length*gateRows k
def arenaRow (k:Nat)(F:List Nat)(G:List Gate)(r j:Nat):Bool :=
  if r<F.length then bitsAt F r j
  else localRow k F (G.getD ((r-F.length)/gateRows k) default)
       ((r-F.length)%gateRows k) j
def arena (k:Nat)(F:List Nat)(G:List Gate):List Bool :=
  (List.ofFn fun a:Fin (arenaRows k F G*(2*k+1)) =>
    arenaRow k F G (a.val/(2*k+1)) (a.val%(2*k+1)))++[true]

theorem arena_length (k:Nat)(F:List Nat)(G:List Gate):
 (arena k F G).length=arenaRows k F G*(2*k+1)+1:=by
 simp [arena]
theorem arena_canonical (k:Nat)(F:List Nat)(G:List Gate):
 Canon (arena k F G):=by
 right; simp [arena]
theorem arena_read (k:Nat)(F:List Nat)(G:List Gate)(r j:Nat)
 (hr:r<arenaRows k F G)(hj:j≤2*k):
 readRow (2*k) r (arena k F G) j=arenaRow k F G r j:=by
 have h:=Nat.mul_le_mul_right (2*k+1) (show r+1≤arenaRows k F G by omega)
 rw [Nat.add_mul,Nat.one_mul] at h
 have hb:r*(2*k+1)+j<arenaRows k F G*(2*k+1):=by omega
 unfold readRow arena
 rw [List.getD_append _ _ _ _ (by simpa using hb)]
 rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hb,Option.getD_some]
 simp only [Nat.mul_comm r (2*k+1),Nat.mul_add_div (by omega : 0<2*k+1),
   Nat.div_eq_of_lt (by omega : j<2*k+1),Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : j<2*k+1)]

theorem field_read (k:Nat)(F:List Nat)(G:List Gate)(r j:Nat)
 (hr:r<F.length)(hj:j≤2*k):
 readRow (2*k) r (arena k F G) j=bitsAt F r j:=by
 rw [arena_read _ _ _ _ _ (by unfold arenaRows;omega) hj,arenaRow,if_pos hr]

theorem gate_read (k:Nat)(F:List Nat)(G:List Gate)(g r j:Nat)
 (hg:g<G.length)(hr:r<gateRows k)(hj:j≤2*k):
 readRow (2*k) (gateBase k F.length g+r) (arena k F G) j =
   localRow k F (G.getD g default) r j :=by
 have hstep:=Nat.mul_le_mul_right (gateRows k) (show g+1≤G.length by omega)
 rw [Nat.add_mul,Nat.one_mul] at hstep
 have hrow:gateBase k F.length g+r<arenaRows k F G:=by
   unfold gateBase arenaRows;omega
 rw [arena_read _ _ _ _ _ hrow hj,arenaRow,if_neg (by unfold gateBase;omega)]
 rw [gateBase,show F.length+g*gateRows k+r-F.length=g*gateRows k+r by omega]
 simp only [Nat.mul_comm g (gateRows k),Nat.mul_add_div (show 0<gateRows k by unfold gateRows;omega),
   Nat.div_eq_of_lt hr,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]

theorem field_value (k:Nat)(F:List Nat)(G:List Gate)(r:Nat)(hr:r<F.length)
 (h:F.getD r 0<2^(2*k)):
 value (2*k) (readRow (2*k) r (arena k F G))=F.getD r 0:=by
 rw [value_congr (g:=bitsAt F r) (fun j hj=>field_read _ _ _ _ _ hr hj.le)]
 exact value_word _ _ h

/-- The generated multiplication auxiliary block follows the original
    bit-local recurrence, with operands supplied by the absolute field rows. -/
theorem arena_mul_valid (k:Nat)(F:List Nat)(G:List Gate)(g:Nat)
 (hg:g<G.length)(hm:(G.getD g default).kind=.mul)
 (hx:(G.getD g default).x<F.length)(hy:(G.getD g default).y<F.length):
 let B:=gateBase k F.length g
 MulRowsLocal k (G.getD g default).x (G.getD g default).y B (B+k+1) (B+2*k+1) (arena k F G):=by
 let B:=gateBase k F.length g
 let x:=bitsAt F (G.getD g default).x
 let y:=bitsAt F (G.getD g default).y
 have H:=mulPack_valid k x y
 have hread (r j:Nat)(hr:r<3*k+1)(hj:j≤2*k):
     readRow (2*k) (B+r) (arena k F G) j=readRow (2*k) (r+2) (mulPack k x y) j:=by
   rw [gate_read _ _ _ _ _ _ hg (by unfold gateRows;omega) hj,
     mulPack_read _ _ _ _ _ (by omega) hj]
   unfold localRow; rw [hm]
 have hx' (j:Nat)(hj:j≤2*k):
     readRow (2*k) (G.getD g default).x (arena k F G) j=readRow (2*k) 0 (mulPack k x y) j:=by
   rw [field_read _ _ _ _ _ hx hj,mulPack_read _ _ _ _ _ (by omega) hj]
   simp [mulRow,x]
 have hy' (j:Nat)(hj:j≤2*k):
     readRow (2*k) (G.getD g default).y (arena k F G) j=readRow (2*k) 1 (mulPack k x y) j:=by
   rw [field_read _ _ _ _ _ hy hj,mulPack_read _ _ _ _ _ (by omega) hj]
   simp [mulRow,y]
 change MulRowsLocal k _ _ B (B+k+1) (B+2*k+1) (arena k F G)
 refine ⟨?_,?_⟩
 · intro j hj
   rw [show B=B+0 by omega,hread 0 j (by omega) hj.le]
   exact H.1 j hj
 · intro i hi
   obtain ⟨hp,h0,hk,ha⟩:=H.2 i hi
   refine ⟨?_,?_,?_,?_⟩
   · intro j hj
     rw [show B+k+1+i=B+(k+1+i) by omega,hread _ _ (by omega) hj.le,
       show k+1+i+2=k+3+i by omega,hp j hj]
     unfold partialRow shifted padded
     rw [hy' i (by omega)]
     split
     · split
       · rw [hx' (j-i) (by omega)]
       · rfl
     · rfl
   · rw [show B+2*k+1+i=B+(2*k+1+i) by omega,hread _ _ (by omega) (by omega),
       show 2*k+1+i+2=2*k+3+i by omega]
     exact h0
   · rw [show B+2*k+1+i=B+(2*k+1+i) by omega,hread _ _ (by omega) (by omega),
       show 2*k+1+i+2=2*k+3+i by omega]
     exact hk
   · intro j hj
     have hh:=ha j hj
     rw [hread (i+1) j (by omega) hj.le,
       show B+2*k+1+i=B+(2*k+1+i) by omega,
       hread (2*k+1+i) (j+1) (by omega) (by omega),
       hread (2*k+1+i) j (by omega) hj.le,
       hread i j (by omega) hj.le,
       show B+k+1+i=B+(k+1+i) by omega,
       hread (k+1+i) j (by omega) hj.le]
     rw [show i+1+2=2+(i+1) by omega,
       show i+2=2+i by omega,show (k+1+i)+2=k+3+i by omega,
       show (2*k+1+i)+2=2*k+3+i by omega]
     exact hh

theorem arena_div_mul_valid (k:Nat)(F:List Nat)(G:List Gate)(g:Nat)
 (hg:g<G.length)(hm:(G.getD g default).kind=.divmod)
 (hx:(G.getD g default).z<F.length)(hy:(G.getD g default).y<F.length):
 let B:=gateBase k F.length g+1
 MulRowsLocal k (G.getD g default).z (G.getD g default).y B (B+k+1) (B+2*k+1) (arena k F G):=by
 let B:=gateBase k F.length g+1
 let x:=bitsAt F (G.getD g default).z
 let y:=bitsAt F (G.getD g default).y
 have H:=mulPack_valid k x y
 have hread (r j:Nat)(hr:r<3*k+1)(hj:j≤2*k):
     readRow (2*k) (B+r) (arena k F G) j=readRow (2*k) (r+2) (mulPack k x y) j:=by
   rw [show B+r=gateBase k F.length g+(r+1) by unfold B;omega,
     gate_read _ _ _ _ _ _ hg (by unfold gateRows;omega) hj,
     mulPack_read _ _ _ _ _ (by omega) hj]
   unfold localRow; rw [hm]; simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false, if_pos (show r+1<3*k+2 by omega), show r+1+1=r+2 by omega];rfl
 have hx' (j:Nat)(hj:j≤2*k):
     readRow (2*k) (G.getD g default).z (arena k F G) j=readRow (2*k) 0 (mulPack k x y) j:=by
   rw [field_read _ _ _ _ _ hx hj,mulPack_read _ _ _ _ _ (by omega) hj]
   simp [mulRow,x]
 have hy' (j:Nat)(hj:j≤2*k):
     readRow (2*k) (G.getD g default).y (arena k F G) j=readRow (2*k) 1 (mulPack k x y) j:=by
   rw [field_read _ _ _ _ _ hy hj,mulPack_read _ _ _ _ _ (by omega) hj]
   simp [mulRow,y]
 change MulRowsLocal k _ _ B (B+k+1) (B+2*k+1) (arena k F G)
 refine ⟨?_,?_⟩
 · intro j hj
   rw [show B=B+0 by omega,hread 0 j (by omega) hj.le]
   exact H.1 j hj
 · intro i hi
   obtain ⟨hp,h0,hk,ha⟩:=H.2 i hi
   refine ⟨?_,?_,?_,?_⟩
   · intro j hj
     rw [show B+k+1+i=B+(k+1+i) by omega,hread _ _ (by omega) hj.le,
       show k+1+i+2=k+3+i by omega,hp j hj]
     unfold partialRow shifted padded
     rw [hy' i (by omega)]
     split
     · split
       · rw [hx' (j-i) (by omega)]
       · rfl
     · rfl
   · rw [show B+2*k+1+i=B+(2*k+1+i) by omega,hread _ _ (by omega) (by omega),
       show 2*k+1+i+2=2*k+3+i by omega]
     exact h0
   · rw [show B+2*k+1+i=B+(2*k+1+i) by omega,hread _ _ (by omega) (by omega),
       show 2*k+1+i+2=2*k+3+i by omega]
     exact hk
   · intro j hj
     have hh:=ha j hj
     rw [hread (i+1) j (by omega) hj.le,
       show B+2*k+1+i=B+(2*k+1+i) by omega,
       hread (2*k+1+i) (j+1) (by omega) (by omega),
       hread (2*k+1+i) j (by omega) hj.le,
       hread i j (by omega) hj.le,
       show B+k+1+i=B+(k+1+i) by omega,
       hread (k+1+i) j (by omega) hj.le]
     rw [show i+1+2=2+(i+1) by omega,
       show i+2=2+i by omega,show (k+1+i)+2=k+3+i by omega,
       show (2*k+1+i)+2=2*k+3+i by omega]
     exact hh

theorem arena_add_valid (k:Nat)(F:List Nat)(G:List Gate)(g:Nat)
 (hg:g<G.length)(hm:(G.getD g default).kind=.add)
 (hx:(G.getD g default).x<F.length)(hy:(G.getD g default).y<F.length)
 (hz:(G.getD g default).z<F.length)
 (hs:value (2*k) (bitsAt F (G.getD g default).x)+
 value (2*k) (bitsAt F (G.getD g default).y)=value (2*k) (bitsAt F (G.getD g default).z)):
 let B:=gateBase k F.length g
 readRow (2*k) B (arena k F G) 0=false ∧
 readRow (2*k) B (arena k F G) (2*k)=false ∧
 AddLocal (2*k) (readRow (2*k) (G.getD g default).x (arena k F G))
    (readRow (2*k) (G.getD g default).y (arena k F G))
    (readRow (2*k) (G.getD g default).z (arena k F G))
    (readRow (2*k) B (arena k F G)):=by
 let B:=gateBase k F.length g
 let x:=bitsAt F (G.getD g default).x
 let y:=bitsAt F (G.getD g default).y
 let z:=bitsAt F (G.getD g default).z
 have hbound:value (2*k) x+value (2*k) y<2^(2*k):=hs ▸ value_bound _ z
 obtain ⟨hc,hval⟩:=add_noncoverflow _ _ _ hbound
 have hbits :=(value_bits_injective (2*k) (sumBits x y) z).mp (hval.trans hs)
 have h3 (j:Nat)(hj:j≤2*k):readRow (2*k) B (arena k F G) j=carry x y j:=by
   rw [show B=B+0 by omega,gate_read _ _ _ _ _ _ hg (by unfold gateRows;omega) hj]
   unfold localRow; rw [hm];rfl
 change readRow (2*k) B (arena k F G) 0=false ∧
    readRow (2*k) B (arena k F G) (2*k)=false ∧ _
 refine ⟨(h3 _ (by omega)).trans rfl,(h3 _ le_rfl).trans hc,?_⟩
 intro j hj
 rw [field_read _ _ _ _ _ hz hj.le,field_read _ _ _ _ _ hx hj.le,
   field_read _ _ _ _ _ hy hj.le,h3 _ hj.le,h3 _ (by omega)]
 exact ⟨(hbits j hj).symm,rfl⟩

theorem arena_retained (k:Nat→Nat)(F:Nat→List Nat)(G:Nat→List Gate)
 (hk:RN ultraBase k)(hf:RN ultraBase (fun i=>(F i).length))
 (hg:RN ultraBase (fun i=>(G i).length)):
 RN ultraBase (fun i=>(arena (k i) (F i) (G i)).length):=by
 have hb:=rn_add (rn_mul (rn_const ultraBase 3) hk) (rn_const ultraBase 3)
 have hw:=rn_add (rn_mul (rn_const ultraBase 2) hk) (rn_const ultraBase 1)
 have h:=rn_add (rn_mul (rn_add hf (rn_mul hg hb)) hw) (rn_const ultraBase 1)
 exact rn_mono h (Filter.Eventually.of_forall fun i=>by rw [arena_length];rfl)

#print axioms arena_length
#print axioms arena_canonical
#print axioms arena_read
#print axioms field_read
#print axioms gate_read
#print axioms field_value
#print axioms arena_mul_valid
#print axioms arena_div_mul_valid
#print axioms arena_add_valid
#print axioms arena_retained
end
end ATG.PaperIVSeries1083
