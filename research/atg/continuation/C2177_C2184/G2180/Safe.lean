import G2180base
namespace ATG.G2180
open ATG.PaperI.Native ATG.G2156 ATG.G2164
set_option maxHeartbeats 5000000

-- This is the exact pair-level dispatch of safe_pair/safe_second:
-- candidate exhausted: drain raw/count parity; host exhausted:
-- drain candidate; both live: compare their scanned second trits.
def scan (F K:Bits) (same parity:Bool):Bool×Bool :=
 match F,K with
 | [],[] => (same,parity)
 | [],_::ks => scan [] ks false parity
 | _::fs,[] => scan fs [] false (!parity)
 | f::fs,k::ks => scan fs ks (same && (f==k)) (!parity)
 termination_by F.length+K.length
 decreasing_by all_goals simp <;> omega

def odd : Bits→Bool
 | []=>false
 | _::xs=> !(odd xs)

theorem scan_exact (F K:Bits) (same p:Bool):
 scan F K same p=(same && (F==K),Bool.xor p (odd F)) := by
 induction F generalizing K same p with
 | nil=>
   induction K generalizing same p with
   | nil=>cases same <;> cases p <;> simp[scan,odd]
   | cons k ks ih=>
     rw[scan,ih false p]
     cases p <;> simp[odd]
 | cons f fs ih=>
   cases K with
   | nil=>
     rw[scan,ih]
     cases p <;> cases ho:odd fs <;> simp[odd,ho]
   | cons k ks=>
     rw[scan,ih]
     cases same <;> cases p <;> cases f <;> cases k <;>
       cases ho:odd fs <;> cases he:(fs==ks) <;> simp[odd,ho,he]

theorem odd_length (F:Bits):odd F=decide (F.length%2=1) := by
 induction F with
 | nil=>rfl
 | cons f fs ih=>
   rw[odd,ih]
   simp only[List.length_cons]
   by_cases h:fs.length%2=1
   · have h':(fs.length+1)%2≠1:=by omega
     simp[h,h']
   · have h':(fs.length+1)%2=1:=by omega
     simp[h,h']

-- Exactly the G2156 literal candidate wire data trits, not host
-- canonicalizer result used as hidden native input.
theorem paired_bit_fields (K:Bits) (tail:List Nat) (j:Nat) (hj:j<K.length):
 (sealedWire K tail).getD (2*(j+1)) 0=1 ∧
 (sealedWire K tail).getD (2*(j+1)+1) 0=bitNat (K.getD j false)+1 := by
 obtain ⟨h1,h2⟩:=body_pair K ([2,2]++tail) j hj
 change (2::1::(wireBody K++[2,2]++tail)).getD (2*(j+1)) 0=1 ∧
   (2::1::(wireBody K++[2,2]++tail)).getD (2*(j+1)+1) 0=_
 rw[show 2*(j+1)=2*j+2 by omega,show 2*j+2+1=(2*j+1)+2 by omega]
 simp only[List.getD_cons_succ,List.append_assoc] at *
 exact ⟨h1,h2⟩

theorem paired_wall_first (K:Bits) (tail:List Nat):
 (sealedWire K tail).getD (2*(K.length+1)) 0=2 := by
 change (2::1::(wireBody K++[2,2]++tail)).getD (2*(K.length+1)) 0=2
 rw[show 2*(K.length+1)=2*K.length+2 by omega]
 simp only[List.getD_cons_succ]
 rw[←wireBody_length]
 simpa only[List.append_assoc] using getD_at_prefix (wireBody K) (2::tail) 2

theorem raw_bit_field (F:Bits) (i:Nat) (hi:i<F.length):
 inputSymbol F (i+1)=bitNat (F.getD i false)+1 := by
 unfold inputSymbol
 rw[if_neg (by omega:i+1≠0),if_pos (by omega:i+1≤F.length)]
 simp only[Nat.add_sub_cancel] <;> cases F.getD i false <;> rfl
theorem raw_wall (F:Bits):inputSymbol F (F.length+1)=3 := by
 unfold inputSymbol
 rw[if_neg (by omega:F.length+1≠0),if_neg (by omega:¬F.length+1≤F.length)]

-- A legal two-row pair comparison preserves the actual equality flag
-- iff old bits match and advances each real head by its prescribed
-- physical count. This is the literal safe_second branch guard.
theorem paired_compare_row (f k:Bool) (same p:Bool) (i j:Nat):
 (same && ((bitNat f+1)==(bitNat k+1)),!p,
   moveHead (moveHead (2*(j+1)) 2) 2,moveHead (i+1) 2)=
 (same && (f==k),!p,2*(j+2),i+2) := by
 cases f <;> cases k <;> simp[bitNat,moveHead] <;> omega

def pick (all same p:Bool):Bool := same || all || !p
def selected (all:Bool) (F K:Bits):Bits :=
 if pick all (scan F K true false).1 (scan F K true false).2 then K else F

theorem selected_eq (all:Bool) (F K:Bits):
 selected all F K = if all || !(odd F) then K else F := by
 rw[selected,scan_exact]
 cases all <;> cases h:odd F <;> cases he:(F==K) <;> simp[pick,h,he]
 all_goals exact Eq.symm (by simpa using he)

-- Physical erased interval and source marker: actual writing only
-- paid cells, preserving every other cell including origin sentinel.
def eraseN (a:Tape) (i:Nat):Nat→Tape
 | 0=>a
 | n+1=>eraseN (cellSet a i 0) (i+1) n

theorem eraseN_cells (a:Tape) (i n j:Nat):
 eraseN a i n j=if i≤j ∧ j<i+n then 0 else a j := by
 induction n generalizing a i with
 | zero=>simp[eraseN];omega
 | succ n ih=>
   rw[eraseN,ih]
   by_cases h:j=i
   · subst j;simp[cellSet]
   · by_cases h0:i+1≤j ∧ j<i+1+n
     · have h1:i≤j ∧ j<i+(n+1):=by omega
       simp[h0,h1]
     · have h1:¬(i≤j ∧ j<i+(n+1)):=by omega
       simp[h0,h1,cellSet,h]

-- Exact eraser read guard at every prior physical nonzero cell:
-- all earlier writes are left of the cursor, so no false blank.
theorem erase_forward_guard (a:Tape) (n k:Nat)
 (hk:k<n) (H:∀ x<n,a (x+1)≠0):
 eraseN a 1 k (k+1)≠0 := by
 rw[eraseN_cells]
 simp only[show ¬(1≤k+1 ∧ k+1<1+k) by omega,if_false]
 exact H k hk
theorem erase_blank_guard (a:Tape) (n:Nat) (H:a (n+1)=0):
 eraseN a 1 n (n+1)=0 := by
 rw[eraseN_cells]
 simp[show ¬(1≤n+1 ∧ n+1<1+n) by omega,H]
theorem erased_origin (a:Tape) (n:Nat):eraseN a 1 n 0=a 0 := by
 simp[eraseN_cells]
theorem erased_middle (a:Tape) (n j:Nat) (hj:j<n):
 eraseN a 1 n (j+1)=0 := by
 rw[eraseN_cells]
 simp[show 1≤j+1 ∧ j+1<1+n by omega]

-- Actual reverse scan walks through erased zeros and finally marker2,
-- so it cannot mistakenly stop on original candidate data marker2.
def backStep (a:Tape) (p:Nat):Nat := if a p=2 then p else moveHead p 0
def backRun (a:Tape):Nat→Nat→Nat
 | 0,p=>p
 | k+1,p=>backRun a k (backStep a p)
theorem back_erased (a:Tape) (n j:Nat) (hj:j≤n):
 backRun (eraseN a 1 n) j j=0 := by
 induction j with
 | zero=>rfl
 | succ j ih=>
   have h:=erased_middle a n j (by omega)
   simp only[backRun,backStep,h,show (0:Nat)≠2 by decide,if_false,moveHead,Nat.add_zero,Nat.add_sub_cancel]
   exact ih (by omega)
theorem back_stop_at_origin (a:Tape) (n:Nat) (H:a 0=2):
 backStep (eraseN a 1 n) 0=0 := by simp[backStep,erased_origin,H]

-- Safe retraction algebra at the precise equality/receipt branch,
-- independent of the correctness of a general candidate map.
def safe {α:Type} [DecidableEq α] (k:α→α) (r:α→α→Bool) (x:α):α :=
 if k x=x then x else if k (k x)=k x ∧ r x (k x)=true then k x else x
def witnessMap {α β:Type} [DecidableEq α] (k:α→α) (r:α→α→Bool)
 (m:α→β→β) (x:α) (w:β):β := if safe k r x=x then w else m x w
theorem safe_fixed {α:Type} [DecidableEq α] (k:α→α) (r:α→α→Bool) (x:α):
 safe k r (safe k r x)=safe k r x := by
 unfold safe at *
 split <;> simp_all
 split <;> simp_all
theorem safe_map_keep {α β:Type} [DecidableEq α] (k:α→α) (r:α→α→Bool)
 (m:α→β→β) (x:α) (w:β) (h:safe k r x=x):
 witnessMap k r m x w=w := by simp[witnessMap,h]
theorem safe_map_changed {α β:Type} [DecidableEq α] (k:α→α) (r:α→α→Bool)
 (m:α→β→β) (x:α) (w:β) (h:safe k r x≠x):
 witnessMap k r m x w=m x w := by simp[witnessMap,h]

-- Every new safe phase has exactly one writable/moving physical lane
-- (paired tape0); other four scratch tapes retain old scanned trits.
def safeRow (d v m im:Nat) (x:Scratch):Row :=
 ⟨d,[v,x.c0.getD x.h0 0,x.c1.getD x.h1 0,x.c2.getD x.h2 0,x.c3.getD x.h3 0,
    im,m,1,1,1,1]⟩
theorem safe_row_apply (F:Bits) (s ih ph d v m im:Nat) (x:Scratch) (out:List Nat):
 applyRow .decision F (cfgWrapper s ih ph x out) (safeRow d v m im x)=
 cfgWrapper d (moveInput F.length ih im) (moveHead ph m) x (out.set ph v) := by
 change cfgWrapper d (moveInput F.length ih im) (moveHead ph m)
   ⟨moveHead x.h0 1,moveHead x.h1 1,moveHead x.h2 1,moveHead x.h3 1,
   x.c0.set x.h0 (x.c0.getD x.h0 0),x.c1.set x.h1 (x.c1.getD x.h1 0),
   x.c2.set x.h2 (x.c2.getD x.h2 0),x.c3.set x.h3 (x.c3.getD x.h3 0)⟩ (out.set ph v)=_
 rw[set_self_getD,set_self_getD,set_self_getD,set_self_getD]
 cases x <;> simp[moveHead]

theorem safe_read_apply (F:Bits) (s ih ph d m im:Nat) (x:Scratch) (out:List Nat):
 applyRow .decision F (cfgWrapper s ih ph x out)
    (safeRow d (out.getD ph 0) m im x)=
 cfgWrapper d (moveInput F.length ih im) (moveHead ph m) x out := by
 rw[safe_row_apply,set_self_getD]

-- Actual row-map obligation is the historical decoded physical table,
-- not an alternative execution semantics.  Any row at this exact
-- index that equals safeRow gives the exact physical step.
theorem safe_native_row (F:Bits) (C:Code) (s ih ph d v m im:Nat) (x:Scratch)
 (out:List Nat) (hl:s<C.q)
 (he:actualRule .decision C F (cfgWrapper s ih ph x out)=safeRow d v m im x):
 step .decision (some C) F (cfgWrapper s ih ph x out)=
 cfgWrapper d (moveInput F.length ih im) (moveHead ph m) x (out.set ph v) := by
 have h':(cfgWrapper s ih ph x out).state<C.q:=hl
 simp only[step,h',if_true,he]
 exact safe_row_apply F s ih ph d v m im x out

-- Actual fallback writes first trit1, then corresponding host bit
-- trit, advances host only on second row, extends paid paired prefix
-- by precisely two cells. This formalizes raw copying after erase.
theorem safe_copy_pair (F:Bits) (s ih d e:Nat) (x:Scratch) (vs tail:List Nat)
 (f:Bool) (hh:ih≤F.length) :
 let pre:=leftPair vs
 let out:=pre++0::0::tail
 applyRow .decision F
   (applyRow .decision F (cfgWrapper s ih pre.length x out)
      (safeRow d 1 2 1 x))
   (safeRow e (bitNat f+1) 2 2 x)=
 cfgWrapper e (ih+1) (pre.length+2) x (leftPair (vs++[bitNat f+1])++tail) := by
 dsimp only
 rw[safe_row_apply,input_stay F ih (by omega),safe_row_apply]
 have hm:moveInput F.length ih 2=ih+1:=by
   unfold moveInput moveHead;omega
 rw[hm]
 have h0:moveHead (leftPair vs).length 2=(leftPair vs).length+1:=by unfold moveHead;omega
 rw[h0]
 have h1:moveHead ((leftPair vs).length+1) 2=(leftPair vs).length+2:=by unfold moveHead;omega
 rw[h1,set_at_prefix]
 have hs:((leftPair vs++1::0::tail).set ((leftPair vs).length+1) (bitNat f+1))=
        leftPair vs++1::(bitNat f+1)::tail:=by
   have e: (leftPair vs++[1]).length=(leftPair vs).length+1:=by simp
   rw[←e,show leftPair vs++1::0::tail=(leftPair vs++[1])++0::tail by simp]
   rw[set_at_prefix]
   simp
 rw[hs,leftPair_append]
 simp[List.append_assoc]

#print axioms safe_row_apply
#print axioms safe_read_apply
#print axioms safe_native_row
#print axioms safe_copy_pair
#print axioms scan_exact
#print axioms odd_length
#print axioms paired_bit_fields
#print axioms paired_wall_first
#print axioms raw_bit_field
#print axioms raw_wall
#print axioms paired_compare_row
#print axioms selected_eq
#print axioms eraseN_cells
#print axioms erase_forward_guard
#print axioms erase_blank_guard
#print axioms erased_origin
#print axioms erased_middle
#print axioms back_erased
#print axioms back_stop_at_origin
#print axioms safe_fixed
#print axioms safe_map_keep
#print axioms safe_map_changed
end ATG.G2180
