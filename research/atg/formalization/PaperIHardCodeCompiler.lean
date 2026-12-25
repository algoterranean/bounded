import PaperIHardNativeScale
import GuardedGateCompiler
import PaperIIINativeScanFormula

/-! The actual varying hard code (not a surrogate vertex oracle) is a
constant-depth projection/OR map of the genuine one-hot edge matrix.
The truth table for short hardwired answers is independent of edges. -/
namespace PaperI.HardNative
open PaperI.Native ATGPaperIIIModNative ATG.GuardedGateCompiler
open ATGPaperIIINativeScanFormula PaperI.NativeFormula
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def edgeAddr (N j u v : Nat) := (j*N+u)*N+v

def EdgeInput (N : Nat) (P : Nat→Nat→Nat) (_ a : Nat) : Prop :=
  P (a/N/N) (a/N%N)=a%N

theorem edgeInput_exact (N j u v : Nat) (hN : 0<N) (hu : u<N) (hv : v<N) (P : Nat→Nat→Nat) :
    EdgeInput N P 0 (edgeAddr N j u v)↔P j u=v := by
  unfold EdgeInput edgeAddr
  have h1 : ((j*N+u)*N+v)/N=j*N+u := by
    rw [Nat.mul_comm (j*N+u) N,Nat.mul_add_div hN]; simp [Nat.div_eq_of_lt hv]
  have h2 : (j*N+u)/N=j := by
    rw [Nat.mul_comm j N,Nat.mul_add_div hN];simp [Nat.div_eq_of_lt hu]
  rw [h1,h2]
  simp [Nat.add_mod,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv]

def nextConst (L : Layout) (v : Nat) : Layout := {L with next := fun _ _=>v}

def sourceLayer (L : Layout) (s : Nat) := (s-pathBase L)/L.N
def sourceVertex (L : Layout) (s : Nat) := (s-pathBase L)%L.N
def variableRow (L : Layout) (s : Nat) : Prop :=
  pathBase L≤s ∧ s<endLive L ∧ sourceLayer L s<L.k

theorem row_template (L : Layout) (s i : Nat) :
    row L s i = row (nextConst L (if variableRow L s then L.next (sourceLayer L s) (sourceVertex L s) else 0)) s i := by
  classical
  unfold row plan nextConst variableRow sourceLayer sourceVertex
  dsimp [trieEnd,emitBase,pathBase,endLive,emitState,pathState,idleReject]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rename_i h0 h1 h2 h3 h4
  simp [Nat.le_of_not_gt h2,h3,h4]

/-- At a genuinely variable row the only varying atom is a destination
choice. All other rows and all non-branch-dependent fields are fixed. -/
def rowGate (L : Layout) (s i c : Nat) : MG :=
  if variableRow L s then
    .any L.N fun v=>.all 2 fun a=>if a.val=0 then
      .read 0 (edgeAddr L.N (sourceLayer L s) (sourceVertex L s) v.val)
      else .const ((rowWord L.q (row (nextConst L v.val) s i)).getD c false)
  else .const ((rowWord L.q (row (nextConst L 0) s i)).getD c false)

theorem rowGate_exact (L : Layout) (H : Fits L) (s i c : Nat) (m : Nat) :
    holds m (EdgeInput L.N L.next) (rowGate L s i c)↔(rowWord L.q (row L s i)).getD c false=true := by
  classical
  have ht:=row_template L s i
  by_cases h:variableRow L s
  · have hu : sourceVertex L s<L.N := Nat.mod_lt _ H.npos
    have hv : L.next (sourceLayer L s) (sourceVertex L s)<L.N := H.next_lt _ h.2.2 _ hu
    rw [if_pos h] at ht
    rw [ht]
    unfold rowGate
    rw [if_pos h]
    change (∃ v : Fin L.N,∀ a : Fin 2,holds m (EdgeInput L.N L.next) (if a.val=0 then .read 0 _ else .const _))↔_
    simp only [Fin.forall_fin_two,Fin.val_zero,Fin.val_one,if_true,show (1:Nat)≠0 by decide,if_false,holds]
    constructor
    · rintro ⟨v,h1,h2⟩
      have he: L.next (sourceLayer L s) (sourceVertex L s)=v.val := (edgeInput_exact _ _ _ _ H.npos hu v.isLt _).mp h1
      simpa [he] using h2
    · intro hbit
      exact ⟨⟨_,hv⟩,(edgeInput_exact _ _ _ _ H.npos hu hv _).mpr rfl,hbit⟩
  · rw [if_neg h] at ht
    rw [ht]
    simp [rowGate,h,holds]

theorem rowGate_depth (L : Layout) (s i c : Nat) : depthBound 2 (rowGate L s i c) := by
  classical
  unfold rowGate
  split
  · intro v a;dsimp only;split <;> trivial
  · trivial

theorem rowGate_fan (L : Layout) (s i c : Nat) : fanBound (max 2 L.N) (rowGate L s i c) := by
  classical
  unfold rowGate
  split
  · refine ⟨le_max_right _ _,fun v=>⟨le_max_left _ _,fun a=>?_⟩⟩
    dsimp only
    split <;> trivial
  · trivial

/-- Every physical bit in the actual marked serialization, including
header, rank-width boundary, all 36 rows, and terminal marker. -/
def codeGate (L : Layout) (x : Nat) : MG :=
  if x<L.q then .const true else if x=L.q then .const false else
  let w:=rowWidth .search L.q
  let r:=(x-(L.q+1))/w
  let c:=(x-(L.q+1))%w
  if r<L.q*36 then rowGate L (r/36) (r/9%4) c
  else .const (decide (x=L.q+1+L.q*36*w))

theorem codeGate_depth (L : Layout) (x : Nat) : depthBound 2 (codeGate L x) := by
  classical
  unfold codeGate
  split <;> try trivial
  split <;> try trivial
  dsimp only
  split <;> try trivial
  exact rowGate_depth _ _ _ _

theorem codeGate_fan (L : Layout) (x : Nat) : fanBound (max 2 L.N) (codeGate L x) := by
  classical
  unfold codeGate
  split <;> try trivial
  split <;> try trivial
  dsimp only
  split <;> try trivial
  exact rowGate_fan _ _ _ _

theorem bodyGate_exact (L : Layout) (H : Fits L) (x m : Nat)
    (hx : x<L.q*36*rowWidth .search L.q) :
    holds m (EdgeInput L.N L.next) (rowGate L ((x/rowWidth .search L.q)/36)
      ((x/rowWidth .search L.q)/9%4) (x%rowWidth .search L.q)) ↔
      ((rows L).flatMap (rowWord L.q)).getD x false=true := by
  let w:=rowWidth .search L.q
  have hw : 0<w := by unfold w rowWidth width;omega
  have hr : x/w<L.q*36 := (Nat.div_lt_iff_lt_mul hw).mpr hx
  have hc : x%w<w := Nat.mod_lt _ hw
  let f : Nat→Bits:=fun j=>rowWord L.q (row L (j/36) (j/9%4))
  have hlen : ∀ j∈List.range (L.q*36),(f j).length=w := fun j _=>rowWord_length _ _ (row_legal L _ _)
  rw [rows,List.flatMap_map]
  change _↔((List.range (L.q*36)).flatMap f).getD x false=true
  rw [rowGate_exact L H]
  change bitAt (f (x/w)) (x%w) ↔ bitAt ((List.range (L.q*36)).flatMap f) x
  rw [flatMap_bit _ f w x 0 hlen]
  constructor
  · intro h
    exact ⟨x/w,by simpa using hr,x%w,hc,by have h:=Nat.mod_add_div x w; rw [Nat.mul_comm] at h;omega,by simpa [List.getD_eq_getElem?_getD,List.getElem?_range hr] using h⟩
  · rintro ⟨r,hr',c,hc',he,hb⟩
    have hr'' : r<L.q*36 := by simpa using hr'
    have he1 : x/w=r := by rw [he,Nat.mul_comm r w,Nat.mul_add_div hw,Nat.div_eq_of_lt hc'];simp
    have he2 : x%w=c := by rw [he];simp [Nat.add_mod,Nat.mod_eq_of_lt hc']
    rw [he1,he2]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_range hr''] using hb

theorem codeGate_exact (L : Layout) (H : Fits L) (x m : Nat) :
    holds m (EdgeInput L.N L.next) (codeGate L x)↔(marked L).getD x false=true := by
  let w:=rowWidth .search L.q
  have hw : 0<w := by unfold w rowWidth width;omega
  let B:=(rows L).flatMap (rowWord L.q)
  have hB : B.length=L.q*36*w := by
    unfold B
    rw [body_length]
    · simp [rows,w]
    · intro r hr;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hr;exact row_legal _ _ _
  have hword : marked L=List.replicate L.q true ++ false::(B++[true]) := by simp [marked,mark,B,List.append_assoc]
  rw [hword]
  unfold codeGate
  by_cases hq:x<L.q
  · simp [hq,holds,List.getD_eq_getElem?_getD,List.getElem?_append]
  · rw [if_neg hq]
    have hz:L.q≤x:=by omega
    by_cases he:x=L.q
    · subst x;simp [holds,List.getD_eq_getElem?_getD,List.getElem?_append]
    · rw [if_neg he]
      let y:=x-(L.q+1)
      have hx:x-L.q=y+1:=by omega
      have hget : (List.replicate L.q true ++ false::(B++[true])).getD x false=(B++[true]).getD y false := by
        simp [List.getD_eq_getElem?_getD,List.getElem?_append,hq,hx]
      rw [hget]
      change holds m (EdgeInput L.N L.next) (if y/w<L.q*36 then rowGate L (y/w/36) (y/w/9%4) (y%w)
        else .const (decide (x=L.q+1+L.q*36*w)))↔_
      by_cases hy:y<L.q*36*w
      · have hyr : y/w<L.q*36 := (Nat.div_lt_iff_lt_mul hw).mpr hy
        rw [if_pos hyr,bodyGate_exact L H y m hy]
        change B.getD y false=true↔(B++[true]).getD y false=true
        simp [List.getD_eq_getElem?_getD,List.getElem?_append,hB,hy]
      · have hyr : ¬y/w<L.q*36 := fun h=>hy ((Nat.div_lt_iff_lt_mul hw).mp h)
        rw [if_neg hyr]
        have h : x=L.q+1+L.q*36*w↔y-L.q*36*w=0 := by omega
        simp [holds,List.getD_eq_getElem?_getD,List.getElem?_append,hB,hy,h,List.getElem?_cons]
        split <;> simp_all

#print axioms codeGate_exact
#print axioms bodyGate_exact
#print axioms edgeInput_exact
#print axioms row_template
#print axioms rowGate_exact
#print axioms rowGate_depth
#print axioms rowGate_fan
#print axioms codeGate_depth
#print axioms codeGate_fan
end
end PaperI.HardNative
