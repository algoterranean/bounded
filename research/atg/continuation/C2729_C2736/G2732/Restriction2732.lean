import Std
namespace ATG.G2732
abbrev Row:=Nat×Nat
abbrev Wires:=List Bool

def nand (a b:Bool):Bool:= !(a&&b)
def read (v:Wires)(i:Nat):Bool:=v.getD i false
def gate (v:Wires)(r:Row):Wires:=v++[nand (read v r.1) (read v r.2)]

def remap (N N' j z:Nat)(inp:Nat→Nat)(p:Nat):Nat:=
  if p<N then inp p else if p<N+j then N'+(p-N) else z

def rowsFrom (N N' z:Nat)(inp:Nat→Nat)(j:Nat):List Row→List Row
  | []=>[]
  | (a,b)::rs=>(remap N N' j z inp a,remap N N' j z inp b)::rowsFrom N N' z inp (j+1) rs

def run (v:Wires)(rs:List Row):Wires:=rs.foldl gate v

theorem read_old (v:Wires)(b:Bool)(i:Nat)(h:i<v.length):read (v++[b]) i=read v i:=by
  simp [read,List.getD_eq_getElem?_getD,List.getElem?_append_left h]
theorem read_new (v:Wires)(b:Bool):read (v++[b]) v.length=b:=by
  simp [read,List.getD_eq_getElem?_getD]
theorem read_missing (v:Wires)(i:Nat)(h:v.length≤i):read v i=false:=by
  simp [read,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

structure Related (N N' j z:Nat)(inp:Nat→Nat)(v v':Wires):Prop where
  len : v.length=N+j
  len' : v'.length=N'+j
  zero : z<N'
  zeroBit : read v' z=false
  inputRange : ∀ p<N,inp p<N'
  wires : ∀ p,read v p=read v' (remap N N' j z inp p)

theorem initial (N N' z:Nat)(inp:Nat→Nat)(v v':Wires)
    (hv:v.length=N)(hv':v'.length=N')(hz:z<N')(hb:read v' z=false)
    (hr:∀ p<N,inp p<N')(he:∀ p<N,read v p=read v' (inp p)):
    Related N N' 0 z inp v v' := by
  refine ⟨by omega,by omega,hz,hb,hr,?_⟩
  intro p;unfold remap
  by_cases h:p<N
  · simpa [h] using he p h
  · rw [if_neg h,if_neg (by omega),hb,read_missing v p (by omega)]

theorem parent_legal (N N' j z:Nat)(inp:Nat→Nat)(hz:z<N')
    (hr:∀ p<N,inp p<N')(p:Nat):remap N N' j z inp p<N'+j:=by
  unfold remap;split
  · rename_i h;have hp:=hr p h;omega
  · split <;> omega

theorem step (N N' j z:Nat)(inp:Nat→Nat)(v v':Wires)(r:Row)
    (H:Related N N' j z inp v v'):
    Related N N' (j+1) z inp (gate v r) (gate v' (remap N N' j z inp r.1,remap N N' j z inp r.2)):=by
  let b:=nand (read v r.1) (read v r.2)
  have he:nand (read v' (remap N N' j z inp r.1)) (read v' (remap N N' j z inp r.2))=b:=by
    rw [←H.wires,←H.wires]
  have hl:=H.len;have hl':=H.len'
  change Related N N' (j+1) z inp (v++[b]) (v'++[_])
  rw [he]
  refine ⟨by simp;omega,by simp;omega,H.zero,?_,H.inputRange,?_⟩
  · rw [read_old _ _ _ (by have:=H.zero;omega),H.zeroBit]
  · intro p
    by_cases hp:p<N+j
    · have hp1:remap N N' j z inp p<N'+j:=parent_legal _ _ _ _ _ H.zero H.inputRange _
      have hm:remap N N' (j+1) z inp p=remap N N' j z inp p:=by
        unfold remap;by_cases h:p<N <;> simp [h,hp,show p<N+(j+1) by omega]
      rw [hm,read_old _ _ _ (by omega),read_old _ _ _ (by omega),H.wires]
    · by_cases heq:p=N+j
      · subst p
        have hm:remap N N' (j+1) z inp (N+j)=N'+j:=by
          unfold remap;rw [if_neg (by omega),if_pos (by omega)];omega
        rw [hm,←hl,←hl',read_new,read_new]
      · have hm:remap N N' (j+1) z inp p=z:=by unfold remap;rw [if_neg (by omega),if_neg (by omega)]
        rw [hm,read_missing _ _ (by simp;omega),read_old _ _ _ (by have:=H.zero;omega),H.zeroBit]

theorem run_related (N N' j z:Nat)(inp:Nat→Nat)(v v':Wires)(rs:List Row)
    (H:Related N N' j z inp v v'):
    Related N N' (j+rs.length) z inp (run v rs) (run v' (rowsFrom N N' z inp j rs)):=by
  induction rs generalizing j v v' with
  | nil=>simpa [run,rowsFrom] using H
  | cons r rs ih=>
    have hs:=step N N' j z inp v v' r H
    have h:=ih (j+1) _ _ hs
    cases r
    simpa [run,rowsFrom,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

/-- Old terminal output equals new literal terminal output, including
malformed forward/out-of-range old parent fields. -/
theorem last_exact (N N' z:Nat)(inp:Nat→Nat)(v v':Wires)(rs:List Row)
    (H:Related N N' 0 z inp v v')(hn:rs.length>0):
    read (run v rs) (N+rs.length-1)=read (run v' (rowsFrom N N' z inp 0 rs)) (N'+rs.length-1):=by
  have h:=run_related N N' 0 z inp v v' rs H
  have hh:=h.wires (N+rs.length-1)
  have hm:remap N N' (0+rs.length) z inp (N+rs.length-1)=N'+rs.length-1:=by
    unfold remap;rw [if_neg (by omega),if_pos (by omega)];omega
  rw [hm] at hh;exact hh

#print axioms read_old
#print axioms read_new
#print axioms read_missing
#print axioms initial
#print axioms parent_legal
#print axioms step
#print axioms run_related
#print axioms last_exact
end ATG.G2732
