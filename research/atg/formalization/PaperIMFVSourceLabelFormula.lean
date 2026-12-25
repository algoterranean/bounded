import PaperIMFVSourceHostLabel
import PaperIMFVAssemble

/-! Literal bounded old-language formula and actual guarded program for
all source AND/OR labels. Its only inputs are numeric heap parameters. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNExponentStd
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.BoundedSelectorEval
open ATG.CoordinateResourcePrograms (Value numEnv strEnv getNS getSS)
open ATG.CanonicalStrings ATG.NonstandardStrings PaperI.HardNative
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def sourceLabelBody (q : Nat) : Formula :=
  let v:=free 0
  let a:=free 1
  let t:=free 2
  let g:=free 3
  let P:=free 4
  (NativeFormula.and (lt v a) (existsN a fun u=>
    let e:=add (mul (numeral 3) u) (numeral 2)
    existsN a fun D=>NativeFormula.and (GraphAt cnExp (add g e) D)
      (NativeFormula.and (le D v) (NativeFormula.and (lt v (mul (numeral 2) D))
        (existsN a fun p=>NativeFormula.and (GraphAt cnExp e p)
          (existsN v fun z=>NativeFormula.and (lt z (add P (mul (succ t) (numeral q))))
            (existsN p fun r=>NativeFormula.and (lt r p)
              (NativeFormula.and (eq v (add (mul z p) r))
                (NativeFormula.all u fun i=>existsN (numeral q) fun w=>
                  NativeFormula.and (lt w (numeral q)) (digitAt 4 a v (mul (numeral 3) i) w)))))))))) 0

def sourceLabelEnv (v a t g P : Nat) : NEnv listModel :=
  fun i=>if i=0 then v else if i=1 then a else if i=2 then t else if i=3 then g else if i=4 then P else (0:Nat)

theorem sourceLabelBody_standard (q v a t g : Nat) (s : SEnv listModel) :
    Eval listModel (sourceLabelEnv v a t g (2^g)) s (sourceLabelBody q)↔
      v<a∧sourceGateTest q t g v := by
  simp only [sourceLabelBody,NativeFormula.and,existsN,NativeFormula.all,lt,eq,le,free,add,mul,succ,one,numeral,
    Eval,evalTerm,push,listModel,sourceLabelEnv,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,
    show (3:Nat)≠2 by decide,show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,
    show (4:Nat)≠3 by decide]
  constructor
  · rintro ⟨⟨hva,hne⟩,u,hu,D,hD,hgraph,hlo,⟨hhi,hhne⟩,p,hp,hpow,z,hz,⟨hz1,hz2⟩,r,hr,⟨hr1,hr2⟩,he,hd⟩
    change v≤a at hva
    change v≠a at hne
    change D≤v at hlo
    change v≤2*D at hhi
    change v≠2*D at hhne
    change z≤2^g+(t+1)*q at hz1
    change z≠2^g+(t+1)*q at hz2
    change v=z*p+r at he
    have hD':D=2^(g+(3*u+2)) := (cnExp_standard_exact _ _ _).mp ((graphAt_eval _ _ _ _ _ _ _).mp hgraph)
    have hP':p=2^(3*u+2) := (cnExp_standard_exact _ _ _).mp ((graphAt_eval _ _ _ _ _ _ _).mp hpow)
    have hhi':v<2*D := by change v≤2*D at hhi;omega
    have h0:v≠0 := by have hh:0<D := hD' ▸ Nat.two_pow_pos _; omega
    have hlog:v.log2=g+3*u+2 := by
      apply (Nat.log2_eq_iff h0).mpr
      rw [show g+3*u+2=g+(3*u+2) by omega,←hD',pow_succ,←hD']
      omega
    have hR:r<p := by change r≤p at hr1;omega
    have hdiv:v/p=z := by
      rw [he,Nat.mul_comm z p,Nat.mul_add_div (hP' ▸ Nat.two_pow_pos _),Nat.div_eq_of_lt hR,Nat.add_zero]
    refine ⟨by omega,h0,u,hlog,?_,?_⟩
    · rw [hlog,show g+3*u+2-g=3*u+2 by omega,←hP',hdiv];omega
    · intro i hi
      obtain ⟨w,hw,⟨hw1,hw2⟩,hwd⟩:=hd i hi
      have hval:2^(3*i)≤a∧w=v/2^(3*i)%4 := (digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mp hwd
      change w≤q at hw1
      rw [←hval.2];omega
  · rintro ⟨hva,h0,u,hlog,hS,hW⟩
    let D:=2^(g+(3*u+2))
    let p:=2^(3*u+2)
    let z:=v/p
    let r:=v%p
    have hlog':v.log2=g+(3*u+2) := by omega
    have hb: D≤v∧v<2*D := by
      have h:= (Nat.log2_eq_iff h0).mp hlog'
      rw [pow_succ] at h
      exact ⟨h.1,by unfold D;omega⟩
    have hp:p≤D := by unfold p D;exact Nat.pow_le_pow_right (by decide) (by omega)
    have h0p:0<p := Nat.two_pow_pos _
    have hu:u≤v := by
      have hd:3*u+2≤2^(3*u+2) := (Nat.lt_two_pow_self).le
      change 2^(3*u+2)≤D at hp
      omega
    have hZ:z<2^g+(t+1)*q := by
      rw [hlog,show g+3*u+2-g=3*u+2 by omega] at hS;exact hS
    have hR:r<p := Nat.mod_lt _ h0p
    have hdiv:v=z*p+r := by
      have hh:=Nat.mod_add_div v p
      change r+p*z=v at hh
      rw [Nat.mul_comm] at hh;omega
    refine ⟨⟨hva.le,hva.ne⟩,u,(show u≤a by omega),D,(show D≤a by omega),?_,hb.1,⟨hb.2.le,hb.2.ne⟩,
      p,(show p≤a by omega),?_,z,Nat.div_le_self _ _,⟨hZ.le,hZ.ne⟩,r,hR.le,⟨hR.le,hR.ne⟩,hdiv,?_⟩
    · apply (graphAt_eval _ _ _ _ _ _ _).mpr
      exact (cnExp_standard_exact _ _ _).mpr rfl
    · apply (graphAt_eval _ _ _ _ _ _ _).mpr
      exact (cnExp_standard_exact _ _ _).mpr rfl
    · intro i hi
      change i≤u at hi
      let w:=v/2^(3*i)%4
      have hw:w<q := hW i hi
      refine ⟨w,hw.le,⟨hw.le,hw.ne⟩,?_⟩
      apply (digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mpr
      change 2^(3*i)≤a∧w=v/2^(3*i)%4
      refine ⟨?_,rfl⟩
      have hpow:2^(3*i)≤p := Nat.pow_le_pow_right (by decide) (by omega)
      omega

def sourceLabelProg (q : Nat) (a t g P : AProgram) : AProgram :=
  .comp (sourceLabelBody q) (.consN a (.consN t (.consN g (.consN P .nilN)))) .nilS a

#print axioms sourceLabelBody_standard
end
end PaperI.MFV
