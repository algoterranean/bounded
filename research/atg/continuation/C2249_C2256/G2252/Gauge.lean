namespace ATG.G2252
open ATG.G2236
variable {α β:Type}
theorem sums_transform (z:α)(z':β)(a:α→α→α)(b:β→β→β)(G:α→β)
 (hz:G z=z') (ha:∀x y,G (a x y)=b (G x) (G y)) (L:List α):
 sums z' b (L.map G)=(sums z a L).map G := by
 induction L with
 | nil=>simp[sums,hz]
 | cons x xs ih=>
   simp only[List.map_cons,sums,ih,List.map_append,List.map_map]
   congr 1
   apply congrArg (fun f=> (sums z a xs).map f)
   funext y
   exact (ha x y).symm

theorem nodup_map_injective (G:α→β)(inj:Function.Injective G)(L:List α):
 (L.map G).Nodup ↔ L.Nodup := by
 induction L with
 | nil=>simp
 | cons a as ih=>
   simp only[List.map_cons,List.nodup_cons,ih,List.mem_map]
   constructor
   · intro ⟨h1,h2⟩
     exact ⟨fun ha=>h1 ⟨a,ha,rfl⟩,h2⟩
   · intro ⟨h1,h2⟩
     exact ⟨fun ⟨b,hb,he⟩=>h1 (by rw[←inj he];exact hb),h2⟩

theorem common_gauge_independence (z:α)(z':β)(a:α→α→α)(b:β→β→β)
 (G:α→β)(inv:β→α)(left:∀x,inv (G x)=x)
 (hz:G z=z') (ha:∀x y,G (a x y)=b (G x) (G y)) (L R:List α):
 (sums z' b ((L.map G)++(R.map G))).Nodup ↔ (sums z a (L++R)).Nodup := by
 have inj:Function.Injective G := by
   intro x y h
   have he:=congrArg inv h
   simpa only[left] using he
 rw[←List.map_append,sums_transform z z' a b G hz ha]
 exact nodup_map_injective G inj _

-- Shared parameter may depend jointly on the row and witness. Exact
-- equivariance makes it irrelevant to the rank flag, not to any unrelated
-- transcript predicates.
theorem joint_parameter_elim {F W U:Type}
 (z:α)(a:α→α→α)(G:U→α→α)(Inv:U→α→α)
 (left:∀u x,Inv u (G u x)=x)
 (hz:∀u,G u z=z)(ha:∀u x y,G u (a x y)=a (G u x) (G u y))
 (L:F→List α)(R:W→List α)(param:F→W→U)(f:F)(w:W):
 (sums z a ((L f).map (G (param f w)) ++ (R w).map (G (param f w)))).Nodup
 ↔ (sums z a (L f++R w)).Nodup :=
 common_gauge_independence z z a a (G (param f w)) (Inv (param f w))
 (left _) (hz _) (ha _) _ _

def shear (t:Int)(v:Int×Int):Int×Int := (v.1,v.2+t*v.1)
def det (v w:Int×Int):Int := v.1*w.2-v.2*w.1
theorem shear_inverse (t:Int)(v:Int×Int):shear (-t) (shear t v)=v := by
 rcases v with ⟨x,y⟩
 simp[shear,Int.neg_mul]
 omega
theorem common_shear_det (t s:Int):
 det (shear t (1,0)) (shear t (1,s))=s := by
 simp[det,shear]
theorem asymmetric_shear_det (t:Int):det (1,0) (shear t (1,0))=t := by
 simp[det,shear]
theorem asymmetric_truth (t:Bool):
 det (1,0) (shear (if t then 1 else 0) (1,0))≠0 ↔ t=true := by
 cases t <;> decide
theorem common_truth (t s:Bool):
 det (shear (if t then 1 else 0) (1,0)) (shear (if t then 1 else 0) (1,if s then 1 else 0))≠0 ↔ s=true := by
 cases t <;> cases s <;> decide

#print axioms sums_transform
#print axioms nodup_map_injective
#print axioms common_gauge_independence
#print axioms joint_parameter_elim
#print axioms shear_inverse
#print axioms common_shear_det
#print axioms asymmetric_shear_det
#print axioms asymmetric_truth
#print axioms common_truth
end ATG.G2252
