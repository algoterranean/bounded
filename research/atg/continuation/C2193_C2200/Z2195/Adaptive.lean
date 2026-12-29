import Std
namespace Z2195
def XorVec (n:Nat):=Fin n→Bool
def zeroVec {n:Nat}:XorVec n:=fun _=>false
def vx {n:Nat} (u v:XorVec n):XorVec n:=fun i=>u i ^^ v i

theorem xor_false (a:Bool): (a ^^ false)=a:=by cases a <;> rfl
theorem xor_self_cancel (a b:Bool): ((a ^^ b) ^^ b)=a:=by cases a <;> cases b <;> rfl
theorem vx_involution {n:Nat} (u v:XorVec n):vx (vx u v) v=u:=by
 funext i;exact xor_self_cancel (u i) (v i)

structure Row (n r:Nat) where
 a : XorVec n→Bool
 b : XorVec r→Bool
 off : Bool

def output {n r:Nat} (row:Row n r) (w:XorVec n) (noise:XorVec r):Bool:=
 (row.b noise ^^ row.a w) ^^ row.off

def run {n r:Nat} (schedule:List Bool→Row n r) (w:XorVec n) (noise:XorVec r)
 (hist:List Bool) : Nat→List Bool
| 0=>[]
| k+1=>let bit:=output (schedule hist) w noise
       bit::run schedule w noise (hist++[bit]) k

def rows {n r:Nat} (schedule:List Bool→Row n r) (hist:List Bool):List Bool→List (Row n r × Bool)
| []=>[]
| bit::tail=>(schedule hist,bit)::rows schedule (hist++[bit]) tail

def fits {n r:Nat} (w:XorVec n) (noise:XorVec r) (rs:List (Row n r × Bool)):Prop:=
 ∀ rb∈rs,output rb.1 w noise=rb.2

theorem run_iff_fits {n r:Nat} (schedule:List Bool→Row n r) (w:XorVec n) (noise:XorVec r)
 (hist t:List Bool):
 run schedule w noise hist t.length=t ↔ fits w noise (rows schedule hist t) := by
 induction t generalizing hist with
 | nil=>simp [run,rows,fits]
 | cons b t ih=>
   constructor
   · intro he
     have hs:output (schedule hist) w noise=b:=by
       simpa [run] using congrArg List.head? he
     have ht:run schedule w noise (hist++[b]) t.length=t:=by
       simpa [run,hs] using congrArg List.tail he
     intro rb hr
     simp only [rows,List.mem_cons] at hr
     rcases hr with e|hr
     · subst rb;exact hs
     · exact (ih (hist++[b])).mp ht rb hr
   · intro he
     have hs:output (schedule hist) w noise=b:=he (schedule hist,b) (by simp [rows])
     have hrest:fits w noise (rows schedule (hist++[b]) t):=by
       intro rb hr;exact he rb (by simp [rows,hr])
     simp [run,hs,(ih (hist++[b])).mpr hrest]

def rowLinear {n r:Nat} (row:Row n r):Prop:=
 row.a zeroVec=false ∧ ∀ u v,row.b (vx u v)=(row.b u ^^ row.b v)

def shiftWorks {n r:Nat} (w:XorVec n) (shift:XorVec r) (rs:List (Row n r × Bool)):Prop:=
 ∀ rb∈rs,rb.1.b shift=rb.1.a w

theorem output_translate {n r:Nat} (row:Row n r) (w:XorVec n) (u delta:XorVec r)
 (linear:rowLinear row) (hd:row.b delta=row.a w):
 output row w u=output row zeroVec (vx u delta) := by
 unfold output
 rw [linear.2,linear.1,hd,xor_false]

theorem fits_translate {n r:Nat} (rs:List (Row n r × Bool)) (w:XorVec n) (noise delta:XorVec r)
 (linear:∀ rb∈rs,rowLinear rb.1) (hs:shiftWorks w delta rs):
 fits w noise rs ↔ fits zeroVec (vx noise delta) rs := by
 constructor
 · intro h rb hr
   exact (output_translate rb.1 w noise delta (linear rb hr) (hs rb hr)).symm.trans (h rb hr)
 · intro h rb hr
   exact (output_translate rb.1 w noise delta (linear rb hr) (hs rb hr)).trans (h rb hr)

theorem adaptive_path_translate {n r:Nat} (schedule:List Bool→Row n r) (hist t:List Bool)
 (w:XorVec n) (noise delta:XorVec r)
 (linear:∀ rb∈rows schedule hist t,rowLinear rb.1)
 (safe:shiftWorks w delta (rows schedule hist t)):
 run schedule w noise hist t.length=t ↔ run schedule zeroVec (vx noise delta) hist t.length=t := by
 rw [run_iff_fits,run_iff_fits]
 exact fits_translate _ _ _ _ linear safe

theorem adaptive_leaf_bijection {n r:Nat} (schedule:List Bool→Row n r) (hist t:List Bool)
 (w:XorVec n) (delta:XorVec r)
 (linear:∀ rb∈rows schedule hist t,rowLinear rb.1)
 (safe:shiftWorks w delta (rows schedule hist t)):
 ∃ f:XorVec r→XorVec r,(∀ x,f (f x)=x) ∧
  (∀ x,run schedule w x hist t.length=t ↔ run schedule zeroVec (f x) hist t.length=t) := by
 refine ⟨fun x=>vx x delta,?_,?_⟩
 · intro x;exact vx_involution x delta
 · intro x;exact adaptive_path_translate schedule hist t w x delta linear safe

-- Every safe accepted transcript may be replayed at the dummy witness.
-- No assumption on rejected/authorized paths is used.
theorem selective_safe_path {n r:Nat} (schedule:List Bool→Row n r) (hist t:List Bool)
 (w:XorVec n) (noise delta:XorVec r) (good:List Bool→Prop)
 (linear:∀ rb∈rows schedule hist t,rowLinear rb.1)
 (safe:shiftWorks w delta (rows schedule hist t)):
 (good t ∧ run schedule w noise hist t.length=t) ↔
 (good t ∧ run schedule zeroVec (vx noise delta) hist t.length=t) := by
 exact and_congr_right (fun _=>adaptive_path_translate schedule hist t w noise delta linear safe)

-- Public checked separator = common assignment to the shared noise variables.
-- Each local equation system may demand a different affine witness shift,
-- but exact agreement on all shared variables permits the union.
theorem local_shift_union {r:Nat} (S T:Fin r→Prop) (f g:XorVec r)
 (same:∀ i,S i → T i → f i=g i) (decS:DecidablePred S):
 ∃ h:XorVec r,(∀ i,S i→h i=f i) ∧ (∀ i,T i→h i=g i) := by
 let h:XorVec r:=fun i=>if S i then f i else g i
 refine ⟨h,?_,?_⟩
 · intro i hs;simp [h,hs]
 · intro i ht
   by_cases hs:S i
   · exact (show h i=f i by simp [h,hs]).trans (same i hs ht)
   · simp [h,hs]

theorem two_private_blocks_union {r:Nat} (S T:Fin r→Prop) (f g:XorVec r)
 (sep:∀ i,S i→¬T i) (decS:DecidablePred S):
 ∃ h:XorVec r,(∀ i,S i→h i=f i) ∧ (∀ i,T i→h i=g i) := by
 exact local_shift_union S T f g (fun i hs ht=>False.elim (sep i hs ht)) decS

def dependsOn {r:Nat} (S:Fin r→Prop) (R:XorVec r→Prop):Prop:=
 ∀ u v,(∀ i,S i→u i=v i)→(R u↔R v)

-- Exact leaf existential projection/erasure with agreement only on the
-- overlap; neither task needs to expose its private shift coordinates.
theorem projected_joint_iff {r:Nat} (S T:Fin r→Prop) (R P:XorVec r→Prop)
 (hr:dependsOn S R) (hp:dependsOn T P) (d:DecidablePred S):
 (∃ h,R h ∧ P h) ↔
 (∃ f g,R f ∧ P g ∧ ∀ i,S i→T i→f i=g i) := by
 constructor
 · intro h;obtain ⟨u,hu,hv⟩:=h;exact ⟨u,u,hu,hv,fun _ _ _=>rfl⟩
 · intro h;obtain ⟨f,g,hf,hg,he⟩:=h
   obtain ⟨u,hus,hut⟩:=local_shift_union S T f g he d
   exact ⟨u,(hr u f hus).mpr hf,(hp u g hut).mpr hg⟩

theorem disjoint_joint_exists {r:Nat} (S T:Fin r→Prop) (R P:XorVec r→Prop)
 (hr:dependsOn S R) (hp:dependsOn T P) (d:DecidablePred S)
 (hd:∀ i,S i→¬T i) (hf:∃ f,R f) (hg:∃ g,P g):
 ∃ h,R h ∧ P h := by
 obtain ⟨f,hf⟩:=hf;obtain ⟨g,hg⟩:=hg
 exact (projected_joint_iff S T R P hr hp d).mpr
   ⟨f,g,hf,hg,fun i hs ht=>False.elim (hd i hs ht)⟩

-- Arithmetic consequence of exact affine-fiber counts. The standard
-- linear algebra supplies countFake=countActual*2^(n-defect).
theorem rank_defect_domination (n k d realCount fakeCount:Nat)
 (hd:d≤k) (he:fakeCount=realCount*2^(n-d)):
 realCount*2^(n-k)≤fakeCount := by
 rw [he]
 exact Nat.mul_le_mul_left realCount (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hd n))

def sumNat (l:List Nat):Nat:=l.sum

theorem sum_domination {T:Type} (ls:List T) (a b:T→Nat) (K:Nat)
 (h:∀ t∈ls,a t*K≤b t):
 (sumNat (ls.map a))*K≤sumNat (ls.map b) := by
 induction ls with
 | nil=>simp [sumNat]
 | cons t ts ih=>
   have ht:=h t (by simp)
   have hs:=ih (fun s hs=>h s (by simp [hs]))
   simp only [sumNat,List.map_cons,List.sum_cons,Nat.add_mul]
   exact Nat.add_le_add ht hs

theorem selected_rank_mass {T:Type} (ls:List T) (a b d:T→Nat) (n k:Nat)
 (h:∀ t∈ls,d t≤k) (fiber:∀ t∈ls,b t=a t*2^(n-d t)):
 (sumNat (ls.map a))*2^(n-k)≤sumNat (ls.map b) := by
 exact sum_domination ls a b _ (fun t ht=>rank_defect_domination n k (d t) (a t) (b t) (h t ht) (fiber t ht))

#print axioms rank_defect_domination
#print axioms sum_domination
#print axioms selected_rank_mass
#print axioms projected_joint_iff
#print axioms disjoint_joint_exists
#print axioms xor_false
#print axioms xor_self_cancel
#print axioms vx_involution
#print axioms run_iff_fits
#print axioms output_translate
#print axioms fits_translate
#print axioms adaptive_path_translate
#print axioms adaptive_leaf_bijection
#print axioms selective_safe_path
#print axioms local_shift_union
#print axioms two_private_blocks_union
end Z2195
