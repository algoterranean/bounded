import Hierarchy2612
import Length2604
namespace ATG.G2612
open ATG.G2604 (ell)
open ATG.G2604 (ell ell_add_bounds ell_mul_lower ell_mul_upper ell_pow2 ell_min ell_max ell_sub_cases ell_div_bounds)
inductive Core where
  | constant : Nat→Core
  | atom : Nat→Nat→Core
  | add : Core→Core→Core
  | mul : Core→Core→Core
  | exp2 : Core→Core
  | mn : Core→Core→Core
  | mx : Core→Core→Core
  | subc : Core→Nat→Core
  | divc : Core→Nat→Core
  | fast : Nat→Core→Core→Core
  | tower : Nat→Core→Core→Core
deriving Inhabited
def levels (x : Nat) : Nat→Nat
  | 0 => x
  | j+1 => ell (levels x j)
def ceval (e : Nat→Nat) : Core→Nat
  | .constant k => k
  | .atom v j => levels (e v) j
  | .add a b => ceval e a+ceval e b
  | .mul a b => ceval e a*ceval e b
  | .exp2 a => 2^(ceval e a)
  | .mn a b => min (ceval e a) (ceval e b)
  | .mx a b => max (ceval e a) (ceval e b)
  | .subc a k => ceval e a-k
  | .divc a k => ceval e a/k
  | .fast r k a => Q r (ceval e k) (ceval e a)
  | .tower r h a => towerPeel r (ceval e h) (ceval e a)
def combine (A B : List Core) (f : Core→Core→List Core) : List Core :=
  A.flatMap fun a => B.flatMap fun b => f a b
theorem combine_mem {A B f a b c}
    (ha : a∈A) (hb : b∈B) (hc : c∈f a b) : c∈combine A B f := by
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,hc⟩⟩
def lenCore : Core → List Core
  | .constant k => [.constant (ell k)]
  | .atom v j => [.atom v (j+1)]
  | .add a b => combine (lenCore a) (lenCore b) (fun x y => [.mx x y,.add (.mx x y) (.constant 1)])
  | .mul a b => .constant 0 :: combine (lenCore a) (lenCore b) (fun x y => [.add x y,.subc (.add x y) 1])
  | .exp2 a => [.add a (.constant 1)]
  | .mn a b => combine (lenCore a) (lenCore b) (fun x y => [.mn x y])
  | .mx a b => combine (lenCore a) (lenCore b) (fun x y => [.mx x y])
  | .subc a k => ((List.range (ell k+2)).map Core.constant) ++
      (lenCore a).flatMap fun x => [x,.subc x 1]
  | .divc a k => if k=0 then [.constant 0] else
      (lenCore a).flatMap fun x => (List.range (ell k+2)).map (Core.subc x)
  | .fast r k a => lenCore a ++ [.add (.fast (r+1) k a) (.constant 1)]
  | .tower r h a => lenCore a ++ [.add (.tower (r+1) h a) (.constant 1)]
theorem lenCore_sound (e : Nat→Nat) (t : Core) :
    ∃ c∈lenCore t, ceval e c=ell (ceval e t) := by
  induction t with
  | constant k => exact ⟨.constant (ell k),by simp [lenCore],rfl⟩
  | atom v j => exact ⟨.atom v (j+1),by simp [lenCore],rfl⟩
  | add a b ia ib =>
    obtain ⟨c,hc,he⟩:=ia; obtain ⟨d,hd,hf⟩:=ib
    have h:=ell_add_bounds (ceval e a) (ceval e b)
    by_cases hq : ell (ceval e a+ceval e b)=max (ell (ceval e a)) (ell (ceval e b))
    · refine ⟨.mx c d,combine_mem hc hd (by simp),?_⟩
      simpa [ceval,he,hf] using hq.symm
    · refine ⟨.add (.mx c d) (.constant 1),combine_mem hc hd (by simp),?_⟩
      simp only [ceval,he,hf]
      omega
  | mul a b ia ib =>
    obtain ⟨c,hc,he⟩:=ia; obtain ⟨d,hd,hf⟩:=ib
    by_cases h0 : ceval e a=0 ∨ ceval e b=0
    · refine ⟨.constant 0,by simp [lenCore],?_⟩
      rcases h0 with h0|h0 <;> simp [ceval,h0,ell]
    · have hlo:=ell_mul_lower (ceval e a) (ceval e b) (by omega) (by omega)
      have hup:=ell_mul_upper (ceval e a) (ceval e b)
      by_cases hh : ell (ceval e a*ceval e b)=ell (ceval e a)+ell (ceval e b)
      · refine ⟨.add c d,List.mem_cons_of_mem _ (combine_mem hc hd (by simp)),?_⟩
        simp [ceval,he,hf,hh]
      · refine ⟨.subc (.add c d) 1,List.mem_cons_of_mem _ (combine_mem hc hd (by simp)),?_⟩
        simp only [ceval,he,hf]
        omega
  | exp2 a ia =>
    exact ⟨.add a (.constant 1),by simp [lenCore],by simp [ceval,ell_pow2]⟩
  | mn a b ia ib =>
    obtain ⟨c,hc,he⟩:=ia; obtain ⟨d,hd,hf⟩:=ib
    exact ⟨.mn c d,combine_mem hc hd (by simp),by simp [ceval,he,hf,ell_min]⟩
  | mx a b ia ib =>
    obtain ⟨c,hc,he⟩:=ia; obtain ⟨d,hd,hf⟩:=ib
    exact ⟨.mx c d,combine_mem hc hd (by simp),by simp [ceval,he,hf,ell_max]⟩
  | subc a k ia =>
    obtain ⟨c,hc,he⟩:=ia
    rcases ell_sub_cases (ceval e a) k with hh|hh|hh
    · refine ⟨c,List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨c,hc,by simp⟩)),?_⟩
      simpa [ceval,he] using hh.symm
    · refine ⟨.subc c 1,List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨c,hc,by simp⟩)),?_⟩
      simp [ceval,he,hh]
    · refine ⟨.constant (ell (ceval e a-k)),List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩)),rfl⟩
  | divc a k ia =>
    by_cases h0:k=0
    · subst k; exact ⟨.constant 0,by simp [lenCore],by simp [ceval,ell]⟩
    obtain ⟨c,hc,he⟩:=ia
    have hh := ell_div_bounds (ceval e a) k (by omega)
    let j := ell (ceval e a)-ell (ceval e a/k)
    have hj : j<ell k+2 := by dsimp [j]; omega
    refine ⟨.subc c j,?_,?_⟩
    · simp only [lenCore,if_neg h0]
      exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
    · simp only [ceval,he,j]; omega
  | fast r k a ik ia =>
    rcases peel_length_cases ell ell_pow2 r (ceval e k) (ceval e a) with hh|hh
    · obtain ⟨c,hc,he⟩:=ia
      exact ⟨c,List.mem_append.mpr (Or.inl hc),by simpa [ceval,hh] using he⟩
    · exact ⟨.add (.fast (r+1) k a) (.constant 1),List.mem_append.mpr (Or.inr (by simp)),by simpa [ceval] using hh.symm⟩
  | tower r h a ih ia =>
    rcases tower_peel_length_cases ell ell_pow2 r (ceval e h) (ceval e a) with hh|hh
    · obtain ⟨c,hc,he⟩:=ia
      exact ⟨c,List.mem_append.mpr (Or.inl hc),by simpa [ceval,hh] using he⟩
    · exact ⟨.add (.tower (r+1) h a) (.constant 1),List.mem_append.mpr (Or.inr (by simp)),by simpa [ceval] using hh.symm⟩
#print axioms lenCore_sound
end ATG.G2612
namespace ATG.G2612
open ATG.G2604 (ell)
inductive Term where
  | core : Core→Term
  | add : Term→Term→Term
  | mul : Term→Term→Term
  | exp2 : Term→Term
  | mn : Term→Term→Term
  | mx : Term→Term→Term
  | subc : Term→Nat→Term
  | divc : Term→Nat→Term
  | len : Term→Term
  | choose : Nat→Term→Term→Term
  | fast : Nat→Term→Term→Term
  | tower : Nat→Term→Term→Term
/-- Predicate truth at a branch is external and completely unrestricted.
Term selection need not compute it; include both branches. -/
def teval (e : Nat→Nat) (test : Nat→Bool) : Term→Nat
  | .core c => ceval e c
  | .add a b => teval e test a+teval e test b
  | .mul a b => teval e test a*teval e test b
  | .exp2 a => 2^(teval e test a)
  | .mn a b => min (teval e test a) (teval e test b)
  | .mx a b => max (teval e test a) (teval e test b)
  | .subc a k => teval e test a-k
  | .divc a k => teval e test a/k
  | .len a => ell (teval e test a)
  | .choose tag a b => if test tag then teval e test a else teval e test b
  | .fast r k a => Q r (teval e test k) (teval e test a)
  | .tower r h a => towerPeel r (teval e test h) (teval e test a)
def normalize : Term→List Core
  | .core c => [c]
  | .add a b => combine (normalize a) (normalize b) (fun x y => [.add x y])
  | .mul a b => combine (normalize a) (normalize b) (fun x y => [.mul x y])
  | .exp2 a => (normalize a).map Core.exp2
  | .mn a b => combine (normalize a) (normalize b) (fun x y => [.mn x y])
  | .mx a b => combine (normalize a) (normalize b) (fun x y => [.mx x y])
  | .subc a k => (normalize a).map (fun x => .subc x k)
  | .divc a k => (normalize a).map (fun x => .divc x k)
  | .len a => (normalize a).flatMap lenCore
  | .choose _ a b => normalize a ++ normalize b
  | .fast r k a => combine (normalize k) (normalize a) (fun x y=>[.fast r x y])
  | .tower r h a => combine (normalize h) (normalize a) (fun x y=>[.tower r x y])
theorem normalize_sound (e : Nat→Nat) (test : Nat→Bool) (t : Term) :
    ∃ c∈normalize t, ceval e c=teval e test t := by
  induction t with
  | core c => exact ⟨c,by simp [normalize],rfl⟩
  | add a b ia ib =>
    obtain ⟨c,hc,he⟩:=ia; obtain ⟨d,hd,hf⟩:=ib
    exact ⟨.add c d,combine_mem hc hd (by simp),by simp [ceval,teval,he,hf]⟩
  | mul a b ia ib =>
    obtain ⟨c,hc,he⟩:=ia; obtain ⟨d,hd,hf⟩:=ib
    exact ⟨.mul c d,combine_mem hc hd (by simp),by simp [ceval,teval,he,hf]⟩
  | exp2 a ia =>
    obtain ⟨c,hc,he⟩:=ia
    exact ⟨.exp2 c,List.mem_map.mpr ⟨c,hc,rfl⟩,by simp [ceval,teval,he]⟩
  | mn a b ia ib =>
    obtain ⟨c,hc,he⟩:=ia; obtain ⟨d,hd,hf⟩:=ib
    exact ⟨.mn c d,combine_mem hc hd (by simp),by simp [ceval,teval,he,hf]⟩
  | mx a b ia ib =>
    obtain ⟨c,hc,he⟩:=ia; obtain ⟨d,hd,hf⟩:=ib
    exact ⟨.mx c d,combine_mem hc hd (by simp),by simp [ceval,teval,he,hf]⟩
  | subc a k ia =>
    obtain ⟨c,hc,he⟩:=ia
    exact ⟨.subc c k,List.mem_map.mpr ⟨c,hc,rfl⟩,by simp [ceval,teval,he]⟩
  | divc a k ia =>
    obtain ⟨c,hc,he⟩:=ia
    exact ⟨.divc c k,List.mem_map.mpr ⟨c,hc,rfl⟩,by simp [ceval,teval,he]⟩
  | len a ia =>
    obtain ⟨c,hc,he⟩:=ia
    obtain ⟨d,hd,hf⟩:=lenCore_sound e c
    exact ⟨d,List.mem_flatMap.mpr ⟨c,hc,hd⟩,by simp [teval,he,hf]⟩
  | choose tag a b ia ib =>
    cases h:test tag
    · obtain ⟨c,hc,he⟩:=ib
      exact ⟨c,List.mem_append.mpr (Or.inr hc),by simp [teval,h,he]⟩
    · obtain ⟨c,hc,he⟩:=ia
      exact ⟨c,List.mem_append.mpr (Or.inl hc),by simp [teval,h,he]⟩
  | fast r k a ik ia =>
    obtain ⟨c,hc,he⟩:=ik; obtain ⟨d,hd,hf⟩:=ia
    exact ⟨.fast r c d,combine_mem hc hd (by simp),by simp [ceval,teval,he,hf]⟩
  | tower r h a ih ia =>
    obtain ⟨c,hc,he⟩:=ih; obtain ⟨d,hd,hf⟩:=ia
    exact ⟨.tower r c d,combine_mem hc hd (by simp),by simp [ceval,teval,he,hf]⟩
#print axioms normalize_sound
end ATG.G2612
