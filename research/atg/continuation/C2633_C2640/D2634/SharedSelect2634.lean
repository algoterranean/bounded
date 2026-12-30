import Std
namespace D2634

abbrev Row:=Nat×Nat
abbrev Rows:=List Row

def nand (x y:Bool):Bool:= !(x && y)
def evalGate (v:List Bool)(r:Row):List Bool:=
  v++[nand (v.getD r.1 false) (v.getD r.2 false)]
def run (x:List Bool)(rs:Rows):List Bool:=rs.foldl evalGate x

theorem run_length (x:List Bool)(rs:Rows):(run x rs).length=x.length+rs.length:=by
  induction rs generalizing x with
  | nil=>simp [run]
  | cons r rs ih=>
    change (run (evalGate x r) rs).length=x.length+(r::rs).length
    rw [ih]
    simp [evalGate];omega

theorem run_append (x:List Bool)(a b:Rows):run x (a++b)=run (run x a) b:=by
  simp [run,List.foldl_append]

theorem getD_append_old (x y:List Bool)(i:Nat)(h:i<x.length):
    (x++y).getD i false=x.getD i false:=by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem run_old (x:List Bool)(rs:Rows)(i:Nat)(h:i<x.length):
    (run x rs).getD i false=x.getD i false:=by
  induction rs generalizing x with
  | nil=>rfl
  | cons r rs ih=>
    change (run (evalGate x r) rs).getD i false=_
    rw [ih]
    · exact getD_append_old _ _ _ h
    · simp [evalGate];omega

-- Plain source rows: NOT(a) is row(a,a); AND(a,b) is NAND(a,b),
-- then NOT of the newly appended wire. OR(a,b) is NOT(a), NOT(b),
-- then NAND of those two new actual wire indices.
def notRows (a:Nat):Rows:=[(a,a)]
def andRows (q a b:Nat):Rows:=[(a,b),(q,q)]
def orRows (q a b:Nat):Rows:=[(a,a),(b,b),(q,q+1)]

theorem emitted_nand (v:List Bool)(a b:Nat):
    (run v [(a,b)]).getD v.length false=nand (v.getD a false) (v.getD b false):=by
  simp [run,evalGate,List.getD_eq_getElem?_getD,List.getElem?_append_right]

theorem emitted_not (v:List Bool)(a:Nat):
    (run v (notRows a)).getD v.length false= !(v.getD a false):=by
  change (run v [(a,a)]).getD v.length false=_
  rw [emitted_nand]
  simp [nand]

theorem emitted_and (v:List Bool)(a b:Nat):
    (run v (andRows v.length a b)).getD (v.length+1) false=
      (v.getD a false && v.getD b false):=by
  let u:=run v [(a,b)]
  have hl:u.length=v.length+1:=by simp [u,run_length]
  change (run (run v [(a,b)]) [(v.length,v.length)]).getD (v.length+1) false=_
  change (run u [(v.length,v.length)]).getD (v.length+1) false=_
  rw [←hl,emitted_nand]
  rw [show u.getD v.length false=nand (v.getD a false) (v.getD b false) from emitted_nand _ _ _]
  simp [nand]

theorem emitted_or (v:List Bool)(a b:Nat)(ha:a<v.length)(hb:b<v.length):
    (run v (orRows v.length a b)).getD (v.length+2) false=
      (v.getD a false || v.getD b false):=by
  let u:=run v [(a,a)]
  let z:=run u [(b,b)]
  have hl:u.length=v.length+1:=by simp [u,run_length]
  have hz:z.length=v.length+2:=by change (run u [(b,b)]).length=_;rw [run_length,hl];rfl
  change (run z [(v.length,v.length+1)]).getD (v.length+2) false=_
  rw [←hz,emitted_nand]
  have hu:u.getD v.length false= !(v.getD a false):=emitted_not v a
  have hb0:u.getD b false=v.getD b false:=run_old _ _ _ hb
  have h1:z.getD v.length false=u.getD v.length false:=run_old _ _ _ (by omega)
  have h2:z.getD (v.length+1) false= !(u.getD b false):=by rw [←hl];exact emitted_not u b
  rw [h1,hu,h2,hb0]
  cases v.getD a false <;>cases v.getD b false <;>rfl

-- A one-hot high-address decoder selects exactly one low-pattern
-- lookup. OR aggregation is literal, not an oracle mux.
def selectFrom (hi lo offset:Nat)(dict:Nat→Nat→Bool):List Nat→Bool
  | []=>false
  | a::as=> (decide (hi=offset) && dict a lo) ||
      selectFrom hi lo (offset+1) dict as

theorem select_below (hi lo offset:Nat)(dict:Nat→Nat→Bool)(ids:List Nat)(h:hi<offset):
    selectFrom hi lo offset dict ids=false:=by
  induction ids generalizing offset with
  | nil=>rfl
  | cons a as ih=>
    simp [selectFrom,show hi≠offset by omega,ih (offset+1) (by omega)]

theorem select_exact (lo offset i:Nat)(dict:Nat→Nat→Bool)(ids:List Nat)(h:i<ids.length):
    selectFrom (offset+i) lo offset dict ids=dict (ids[i]) lo:=by
  induction ids generalizing offset i with
  | nil=>simp at h
  | cons a as ih=>
    cases i with
    | zero=>
      have he:=select_below offset lo (offset+1) dict as (by omega)
      simp [selectFrom,he]
    | succ i=>
      have h0:i<as.length:=by simpa using h
      have he:=ih (offset+1) i h0
      have hne:(offset+1)+i≠offset:=by omega
      have hh:offset+(i+1)=(offset+1)+i:=by omega
      rw [hh]
      simpa [selectFrom,hne] using he

def xorRows (q a b:Nat):Rows:=[(a,b),(a,q),(b,q),(q+1,q+2)]

theorem emitted_xor (v:List Bool)(a b:Nat)(ha:a<v.length)(hb:b<v.length):
    (run v (xorRows v.length a b)).getD (v.length+3) false=
      Bool.xor (v.getD a false) (v.getD b false):=by
  let u:=run v [(a,b)]
  let z:=run u [(a,v.length)]
  let w:=run z [(b,v.length)]
  have hu:u.length=v.length+1:=by simp [u,run_length]
  have hz:z.length=v.length+2:=by change (run u [(a,v.length)]).length=_;rw [run_length,hu];rfl
  have hw:w.length=v.length+3:=by change (run z [(b,v.length)]).length=_;rw [run_length,hz];rfl
  change (run w [(v.length+1,v.length+2)]).getD (v.length+3) false=_
  rw [←hw,emitted_nand]
  have h0:u.getD v.length false=nand (v.getD a false) (v.getD b false):=emitted_nand _ _ _
  have ha0:u.getD a false=v.getD a false:=run_old _ _ _ ha
  have hb0:u.getD b false=v.getD b false:=run_old _ _ _ hb
  have hz0:z.getD v.length false=u.getD v.length false:=run_old _ _ _ (by omega)
  have hzb:z.getD b false=u.getD b false:=run_old _ _ _ (by omega)
  have h1:z.getD (v.length+1) false=nand (u.getD a false) (u.getD v.length false):=by
    rw [←hu];exact emitted_nand _ _ _
  have h2:w.getD (v.length+2) false=nand (z.getD b false) (z.getD v.length false):=by
    rw [←hz];exact emitted_nand _ _ _
  have h3:w.getD (v.length+1) false=z.getD (v.length+1) false:=run_old _ _ _ (by omega)
  rw [h3,h1,h2,ha0,hzb,hb0,hz0,h0]
  cases v.getD a false <;>cases v.getD b false <;>rfl

-- If a sequence of real compact compilations adds at most B gates
-- per reached round (including XOR), reserving R*B pays every reply
-- and two trailing gates are always available for identity padding.
theorem adaptive_paid (base B G R:Nat)(h:base+R*B+2≤G)
    (cost:Nat→Nat)(h0:cost 0≤base)(hs:∀ i<R,cost (i+1)≤cost i+B):
    ∀ i≤R,cost i+2≤G:=by
  have hh:∀ i≤R,cost i≤base+i*B:=by
    intro i hi
    induction i with
    | zero=>simpa using h0
    | succ i ih=>
      have ha:=ih (by omega)
      have hb:=hs i (by omega)
      rw [Nat.succ_mul];omega
  intro i hi
  have a:=hh i hi
  have b:=Nat.mul_le_mul_right B hi
  omega

#print axioms emitted_xor
#print axioms adaptive_paid
#print axioms run_length
#print axioms run_old
#print axioms emitted_nand
#print axioms emitted_not
#print axioms emitted_and
#print axioms emitted_or
#print axioms select_exact
end D2634
