import Std
namespace ATG.G2148

inductive Mode where
 | equal | pendingA | pendingB | lt | gt
 deriving DecidableEq

def step : Mode→Bool→Bool→Mode
 | .equal,true,false=>.pendingA
 | .equal,false,true=>.pendingB
 | .pendingA,_,true=>.lt
 | .pendingB,true,_=>.gt
 | x,_,_=>x

def finish : Mode→Ordering
 | .equal=>.eq
 | .pendingA=>.gt
 | .pendingB=>.lt
 | .lt=>.lt
 | .gt=>.gt

def scan (m:Mode) : List Bool→List Bool→Ordering
 | a::as,b::bs=>scan (step m a b) as bs
 | _,_=>finish m

def indices (i:Nat) : List Bool→List Nat
 | []=>[]
 | a::as=>if a then i::indices (i+1) as else indices (i+1) as

def lexCmp : List Nat→List Nat→Ordering
 | [],[]=>.eq
 | [],_::_=>.lt
 | _::_,[]=>.gt
 | a::as,b::bs=>if a<b then .lt else if b<a then .gt else lexCmp as bs

theorem scan_lt (a b:List Bool) (h:a.length=b.length):
 scan .lt a b=.lt := by
 induction a generalizing b with
 | nil=>cases b <;> simp_all[scan,finish]
 | cons a as ih=>
   cases b with
   | nil=>simp at h
   | cons b bs=>exact ih bs (by simpa using h)

theorem scan_gt (a b:List Bool) (h:a.length=b.length):
 scan .gt a b=.gt := by
 induction a generalizing b with
 | nil=>cases b <;> simp_all[scan,finish]
 | cons a as ih=>
   cases b with
   | nil=>simp at h
   | cons b bs=>exact ih bs (by simpa using h)

theorem scan_pending A B (h:A.length=B.length):
 (scan .pendingA A B=if true∈B then .lt else .gt) ∧
 (scan .pendingB A B=if true∈A then .gt else .lt) := by
 induction A generalizing B with
 | nil=>cases B <;> simp_all[scan,finish]
 | cons a as ih=>
   cases B with
   | nil=>simp at h
   | cons b bs=>
     have h':as.length=bs.length:=by simpa using h
     obtain ⟨ha,hb⟩:=ih bs h'
     cases a <;> cases b <;> simp[scan,step,ha,hb,scan_lt _ _ h',scan_gt _ _ h']

theorem indices_empty (i:Nat) (a:List Bool):
 indices i a=[] ↔ true∉a := by
 induction a generalizing i with
 | nil=>simp[indices]
 | cons a as ih=>cases a <;> simp[indices,ih]

theorem indices_ge (i:Nat) (a:List Bool) (j:Nat) (h:j∈indices i a):i≤j := by
 induction a generalizing i with
 | nil=>simp[indices] at h
 | cons a as ih=>
   cases a
   · have hh:=ih (i+1) (by simpa[indices] using h)
     omega
   · simp[indices] at h
     rcases h with rfl|h
     · exact Nat.le_refl _
     · have hh:=ih (i+1) h
       omega

theorem indices_head_gt (i:Nat) (a:List Bool) (j:Nat) (js:List Nat)
 (h:indices (i+1) a=j::js):i<j := by
 have hm:j∈indices (i+1) a:=by rw[h];simp
 have hh:=indices_ge (i+1) a j hm
 omega

-- The two pending modes are essential: the first set-bit difference
-- does not decide lexicographic order if the other list ends earlier.
theorem lex_first_A (i:Nat) (a b:List Bool):
 lexCmp (i::indices (i+1) a) (indices (i+1) b)=if true∈b then .lt else .gt := by
 cases he:indices (i+1) b with
 | nil=>
   have hn: true∉b:=(indices_empty _ _).mp he
   simp[lexCmp,hn]
 | cons j js=>
   have hh:=indices_head_gt i b j js he
   have hm:true∈b:=by
     by_cases h:true∈b
     · exact h
     · have hn:indices (i+1) b=[]:=(indices_empty _ _).mpr h
       rw[he] at hn;contradiction
   simp[lexCmp,hh,hm]

theorem lex_first_B (i:Nat) (a b:List Bool):
 lexCmp (indices (i+1) a) (i::indices (i+1) b)=if true∈a then .gt else .lt := by
 cases he:indices (i+1) a with
 | nil=>
   have hn: true∉a:=(indices_empty _ _).mp he
   simp[lexCmp,hn]
 | cons j js=>
   have hh:=indices_head_gt i a j js he
   have hm:true∈a:=by
     by_cases h:true∈a
     · exact h
     · have hn:indices (i+1) a=[]:=(indices_empty _ _).mpr h
       rw[he] at hn;contradiction
   simp[lexCmp,hh,hm,show ¬j<i by omega]

theorem scan_exact (i:Nat) (a b:List Bool) (h:a.length=b.length):
 scan .equal a b=lexCmp (indices i a) (indices i b) := by
 induction a generalizing b i with
 | nil=>cases b <;> simp_all[scan,finish,indices,lexCmp]
 | cons a as ih=>
   cases b with
   | nil=>simp at h
   | cons b bs=>
     have h':as.length=bs.length:=by simpa using h
     obtain ⟨ha,hb⟩:=scan_pending as bs h'
     cases a <;> cases b
     · simp[scan,step,indices,ih (i+1) bs h']
     · simp[scan,step,indices,hb,lex_first_B]
     · simp[scan,step,indices,ha,lex_first_A]
     · simp[scan,step,indices,lexCmp,ih (i+1) bs h']

-- Dense renaming by rank of surviving names cannot increase any unary
-- raw name: number of active smaller indices ≤ old index.
def rank : Nat→List Bool→Nat
 | 0,_=>0
 | _+1,[]=>0
 | n+1,b::bs=>rank n bs+(if b then 1 else 0)

theorem rank_le (i:Nat) (bs:List Bool):rank i bs≤i := by
 induction i generalizing bs with
 | zero=>simp[rank]
 | succ i ih=>
   cases bs with
   | nil=>simp[rank]
   | cons b bs=>
     have hh:=ih bs
     cases b <;> simp[rank] <;> omega

theorem rank_mono_step (i:Nat) (bs:List Bool):rank i bs≤rank (i+1) bs := by
 induction i generalizing bs with
 | zero=>simp[rank]
 | succ i ih=>
   cases bs with
   | nil=>simp[rank]
   | cons b bs=>
     have hh:=ih bs
     simp[rank]
     omega

theorem literal_raw_nonexpanding (i:Nat) (bs:List Bool):
 3*(rank i bs+3)≤3*(i+3) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (rank_le _ _) _)

def cost {α:Type} (f:α→Nat) : List α→Nat
 | []=>0
 | x::xs=>f x+cost f xs

theorem cost_sublist {α:Type} (f:α→Nat) (a b:List α) (h:a.Sublist b):
 cost f a≤cost f b := by
 induction h with
 | slnil=>simp[cost]
 | cons x h ih=>simp[cost];omega
 | cons₂ x h ih=>simp[cost];omega

theorem cost_perm {α:Type} (f:α→Nat) (a b:List α) (h:a.Perm b):
 cost f a=cost f b := by
 induction h with
 | nil=>rfl
 | cons x _ ih=>simp[cost,ih]
 | swap x y xs=>simp[cost];omega
 | trans _ _ ih1 ih2=>exact ih1.trans ih2

abbrev Lit:=Nat×Bool
abbrev Cl:=List Lit
def literalCost (l:Lit):Nat:=3*(l.1+3)
def clauseCost (c:Cl):Nat:=6+cost literalCost c
def dense (bs:List Bool) (c:Cl):Cl:=c.map (fun l=>(rank l.1 bs,l.2))

theorem dense_cost (bs:List Bool) (c:Cl):
 clauseCost (dense bs c)≤clauseCost c := by
 unfold clauseCost
 induction c with
 | nil=>simp[dense,cost]
 | cons l c ih=>
   simp only[dense,List.map_cons,cost,literalCost] at *
   have hr:=literal_raw_nonexpanding l.1 bs
   omega

-- Sorting/dedup stages can be witnessed by permutation followed by
-- deletion of occurrences; each level preserves or shrinks exact cost.
theorem clause_selected_cost (bs:List Bool) (old perm kept:Cl)
 (hp:old.Perm perm) (hs:kept.Sublist perm):
 clauseCost (dense bs kept)≤clauseCost old := by
 have hd:=dense_cost bs kept
 have hc:=cost_sublist literalCost kept perm hs
 have he:=cost_perm literalCost old perm hp
 unfold clauseCost at *
 omega

theorem cost_pointwise (a b:List Cl) (hl:a.length=b.length)
 (hw:∀ i<a.length,clauseCost (a.getD i [])≤clauseCost (b.getD i [])):
 cost clauseCost a≤cost clauseCost b := by
 induction a generalizing b with
 | nil=>simp[cost]
 | cons c cs ih=>
   cases b with
   | nil=>simp at hl
   | cons k ks=>
     have hlen:cs.length=ks.length:=by simpa using hl
     have hhead:=hw 0 (by simp)
     have htail:∀ i<cs.length,clauseCost (cs.getD i [])≤clauseCost (ks.getD i []):=by
       intro i hi
       exact hw (i+1) (by simp;omega)
     have hrec:=ih ks hlen htail
     simp only[List.getD_cons_zero] at hhead
     simp[cost]
     omega

theorem formula_selected_cost (old perm kept:List Cl)
 (new:List Cl) (hp:old.Perm perm) (hs:kept.Sublist perm)
 (hl:new.length=kept.length)
 (hw:∀ i<new.length,clauseCost (new.getD i [])≤clauseCost (kept.getD i [])):
 cost clauseCost new≤cost clauseCost old := by
 have hc:=cost_sublist clauseCost kept perm hs
 have he:=cost_perm clauseCost old perm hp
 have hh:=cost_pointwise new kept hl hw
 omega

#print axioms cost_sublist
#print axioms cost_perm
#print axioms dense_cost
#print axioms clause_selected_cost
#print axioms cost_pointwise
#print axioms formula_selected_cost
#print axioms scan_lt
#print axioms scan_gt
#print axioms scan_pending
#print axioms indices_empty
#print axioms indices_ge
#print axioms indices_head_gt
#print axioms lex_first_A
#print axioms lex_first_B
#print axioms scan_exact
#print axioms rank_le
#print axioms rank_mono_step
#print axioms literal_raw_nonexpanding
end ATG.G2148
