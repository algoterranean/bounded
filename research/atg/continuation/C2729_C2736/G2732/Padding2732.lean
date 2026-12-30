import Restriction2732
namespace ATG.G2732.Padding
open ATG.G2732

def constRows (N:Nat):List Row:=[(0,0),(0,N),(N+1,N+1)]

theorem const_exact (v:Wires)(hn:0<v.length):
    let u:=run v (constRows v.length)
    u.length=v.length+3 ∧ read u (v.length+1)=true ∧ read u (v.length+2)=false ∧
      (∀ i<v.length,read u i=read v i):=by
  let N:=v.length
  let a:=nand (read v 0) (read v 0)
  have ha:run v [(0,0)]=v++[a]:=rfl
  let b:=nand (read v 0) a
  have h0:read (v++[a]) 0=read v 0:=read_old _ _ _ hn
  have h1:read (v++[a]) N=a:=read_new _ _
  have hb:b=true:=by dsimp [b,a,nand];cases read v 0 <;> rfl
  have hnew:run v (constRows N)=((v++[a])++[b])++[false]:=by
    change gate (gate (gate v (0,0)) (0,N)) (N+1,N+1)=_
    change gate (gate (v++[a]) (0,N)) (N+1,N+1)=_
    unfold gate
    rw [h0,h1]
    change ((v++[a])++[b])++[nand (read ((v++[a])++[b]) (N+1)) (read ((v++[a])++[b]) (N+1))]=_
    have hr:read ((v++[a])++[b]) (N+1)=b:=by
      have hl:(v++[a]).length=N+1:=by simp [N]
      rw [←hl,read_new]
    rw [hr,hb];rfl
  rw [hnew]
  have hl:(v++[a]).length=N+1:=by simp [N]
  have hl2:((v++[a])++[b]).length=N+2:=by simp [N]
  refine ⟨by simp,?_,?_,?_⟩
  · rw [read_old _ _ _ (by omega),←hl,read_new,hb]
  · rw [←hl2,read_new]
  · intro i hi
    rw [read_old _ _ _ (by omega),read_old _ _ _ (by omega),read_old _ _ _ hi]

def pad2 (x:Bool):Bool:=nand (nand x x) (nand x x)
def pad3 (x:Bool):Bool:=nand (nand x x) (nand x (nand x x))
theorem pad2_exact (x:Bool):pad2 x=x:=by cases x <;> decide
theorem pad3_exact (x:Bool):pad3 x=x:=by cases x <;> decide

theorem gap (g h:Nat)(H:g+5≤h):∃ a b:Nat,h-(g+3)=2*a+3*b:=by
  have d:h-(g+3)≥2:=by omega
  by_cases he:(h-(g+3))%2=0
  · exact ⟨(h-(g+3))/2,0,by omega⟩
  · exact ⟨(h-(g+3)-3)/2,1,by omega⟩

#print axioms const_exact
#print axioms pad2_exact
#print axioms pad3_exact
#print axioms gap
end ATG.G2732.Padding
