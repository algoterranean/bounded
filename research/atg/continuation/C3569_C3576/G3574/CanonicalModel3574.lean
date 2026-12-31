import BaselineCanonical3574
namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof
open ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 4000000

def zeroWord3574 (P:Structure):P.Carrier:=P.func (.zero:Code 0) Fin.elim0
theorem value_zeroWord3574 (P:Structure){n:Nat}(x:Env P n):value P (z:Term n) x=zeroWord3574 P:=by
  change P.func (.zero:Code 0) _=P.func (.zero:Code 0) _
  congr 1
  funext j;exact Fin.elim0 j

def fiveEnv3574 {α:Type}(E D F Z a:α):Fin 5→α:=![a,Z,F,D,E]
def baseMap3574:Sub 6 5:=![.var 0,.var 1,z,.var 2,.var 3,.var 4]
def zeroBaseMap3574:Sub 6 5:=![z,.var 1,z,.var 2,.var 3,.var 4]
def emptyBaseMap3574:Sub 6 5:=![z,z,z,.var 2,.var 3,.var 4]
def baseAtom3574:OpenFormula 5:=openSub baseMap3574 actualReducedAtom
def zeroBaseAtom3574:OpenFormula 5:=openSub zeroBaseMap3574 actualReducedAtom
def emptyBaseAtom3574:OpenFormula 5:=openSub emptyBaseMap3574 actualReducedAtom
def canonAtom3574:OpenFormula 5:=
  .and baseAtom3574 (.and (.imp zeroBaseAtom3574 (.eq (.var 0) z))
    (.imp (.eq (.var 2) z) (.and (.eq (.var 1) z) (.eq (.var 0) z))))

def BaseM3574 (P:Structure)(E D F Z a:P.Carrier):Prop:=
  Holds P (sixEnv E D F (zeroWord3574 P) Z a) (embedOpen actualReducedAtom)
def CanonM3574 (P:Structure)(E D F Z a:P.Carrier):Prop:=
  BaseM3574 P E D F Z a∧
  (BaseM3574 P E D F Z (zeroWord3574 P)→a=zeroWord3574 P)∧
  (F=zeroWord3574 P→Z=zeroWord3574 P∧a=zeroWord3574 P)

theorem base_env3574 (P:Structure)(x:Env P 5):
    envSub P x baseMap3574=sixEnv (x 4) (x 3) (x 2) (zeroWord3574 P) (x 1) (x 0)∧
    envSub P x zeroBaseMap3574=sixEnv (x 4) (x 3) (x 2) (zeroWord3574 P) (x 1) (zeroWord3574 P)∧
    envSub P x emptyBaseMap3574=sixEnv (x 4) (x 3) (x 2) (zeroWord3574 P) (zeroWord3574 P) (zeroWord3574 P):=by
  refine ⟨?_,?_,?_⟩ <;> funext j <;> fin_cases j <;> first | rfl | exact value_zeroWord3574 P x

theorem base_atoms_exact3574 (P:Structure)(x:Env P 5):
    (Holds P x (embedOpen baseAtom3574)↔BaseM3574 P (x 4) (x 3) (x 2) (x 1) (x 0))∧
    (Holds P x (embedOpen zeroBaseAtom3574)↔BaseM3574 P (x 4) (x 3) (x 2) (x 1) (zeroWord3574 P))∧
    (Holds P x (embedOpen emptyBaseAtom3574)↔BaseM3574 P (x 4) (x 3) (x 2) (zeroWord3574 P) (zeroWord3574 P)):=by
  obtain ⟨h,j,k⟩:=base_env3574 P x
  unfold baseAtom3574 zeroBaseAtom3574 emptyBaseAtom3574 BaseM3574
  rw [openSub_exact,h,openSub_exact,j,openSub_exact,k]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem canon_atom_exact3574 (P:Structure)(x:Env P 5):
    Holds P x (embedOpen canonAtom3574)↔CanonM3574 P (x 4) (x 3) (x 2) (x 1) (x 0):=by
  obtain ⟨h,j,_⟩:=base_atoms_exact3574 P x
  change (Holds P x (embedOpen baseAtom3574) ∧
    (Holds P x (embedOpen zeroBaseAtom3574)→x 0=value P z x)∧
      (x 2=value P z x→x 1=value P z x∧x 0=value P z x))↔_
  rw [h,j,value_zeroWord3574];rfl

theorem std_base3574 (E D F Z a:Nat):
    BaseM3574 standardStructure E D F Z a↔baseline3574 E D F Z a:=by
  unfold BaseM3574 baseline3574 reducedGameActual
  change Holds standardStructure (sixEnv E D F (0:Nat) Z a) _↔_
  exact standard_open _ _

theorem std_canon3574 (E D F Z a:Nat):
    CanonM3574 standardStructure E D F Z a↔canonBaseline3574 E D F Z a:=by
  unfold CanonM3574 canonBaseline3574
  rw [std_base3574,std_base3574]
  rfl

def emptyLaw3574:OpenFormula 5:=
  .imp (.and baseAtom3574 (.eq (.var 2) z)) emptyBaseAtom3574

theorem emptyLaw_standard3574 (x:Args 5):standardEval x emptyLaw3574:=by
  rw [←standard_open]
  change (Holds standardStructure x (embedOpen baseAtom3574)∧x 2=value standardStructure z x)→
    Holds standardStructure x (embedOpen emptyBaseAtom3574)
  obtain ⟨h,_,j⟩:=base_atoms_exact3574 standardStructure x
  rw [h,j]
  intro ha
  have hf:x 2=(0:Nat):=ha.2
  have hh:baseline3574 (x 4) (x 3) 0 (x 1) (x 0):=by
    rw [←hf];exact (std_base3574 _ _ _ _ _).mp ha.1
  have he:=baseline_empty3574 _ _ _ _ hh
  rw [hf]
  exact (std_base3574 _ _ _ _ _).mpr he

theorem model_empty3574 {P:Structure}(HU:UOpen P)(E D F Z a:P.Carrier)
    (hf:F=zeroWord3574 P)(h:BaseM3574 P E D F Z a):
    BaseM3574 P E D F (zeroWord3574 P) (zeroWord3574 P):=by
  let x:=fiveEnv3574 E D F Z a
  have hL:=HU emptyLaw3574 emptyLaw_standard3574 x
  change (Holds P x (embedOpen baseAtom3574)∧x 2=value P z x)→
    Holds P x (embedOpen emptyBaseAtom3574) at hL
  obtain ⟨hb,_,hc⟩:=base_atoms_exact3574 P x
  rw [hb,hc,value_zeroWord3574] at hL
  exact hL ⟨h,hf⟩

theorem canon_choice_model3574 {P:Structure}(HU:UOpen P)(E D F Z a:P.Carrier)
    (h:BaseM3574 P E D F Z a):∃Z' a',CanonM3574 P E D F Z' a':=by
  classical
  by_cases hf:F=zeroWord3574 P
  · exact ⟨_,_,model_empty3574 HU E D F Z a hf h,fun _=>rfl,fun _=>⟨rfl,rfl⟩⟩
  · by_cases hz:BaseM3574 P E D F Z (zeroWord3574 P)
    · exact ⟨Z,_,hz,fun _=>rfl,fun hh=>(hf hh).elim⟩
    · exact ⟨Z,a,h,fun hh=>(hz hh).elim,fun hh=>(hf hh).elim⟩

-- Two actual canonical replies (including malformed dummy) have identical Z.
-- Reversed 7 slots [a',Z',a,Z,F,D,E].
def canonMapA3574 : Sub 5 7:=![.var 2,.var 3,.var 4,.var 5,.var 6]
def canonMapB3574 : Sub 5 7:=![.var 0,.var 1,.var 4,.var 5,.var 6]
def uniqueLaw3574:OpenFormula 7:=
  .imp (.and (openSub canonMapA3574 canonAtom3574) (openSub canonMapB3574 canonAtom3574))
    (.eq (.var 3) (.var 1))

theorem canon_maps3574 (P:Structure)(x:Env P 7):
    envSub P x canonMapA3574=fiveEnv3574 (x 6) (x 5) (x 4) (x 3) (x 2)∧
    envSub P x canonMapB3574=fiveEnv3574 (x 6) (x 5) (x 4) (x 1) (x 0):=by
  refine ⟨?_,?_⟩ <;> funext j <;> fin_cases j <;> rfl

theorem uniqueLaw_standard3574 (x:Args 7):standardEval x uniqueLaw3574:=by
  rw [←standard_open]
  unfold uniqueLaw3574
  simp only [embedOpen,Holds,openSub_exact]
  obtain ⟨ha,hb⟩:=canon_maps3574 standardStructure x
  rw [ha,hb]
  simp only [canon_atom_exact3574,fiveEnv3574]
  intro h
  exact canon_z_unique3574 _ _ _ _ _ _ _ ((std_canon3574 _ _ _ _ _).mp h.1) ((std_canon3574 _ _ _ _ _).mp h.2)

theorem canon_model_unique3574 {P:Structure}(HU:UOpen P)(E D F Z a Z' a':P.Carrier)
    (h:CanonM3574 P E D F Z a)(h':CanonM3574 P E D F Z' a'):Z=Z':=by
  let x:Env P 7:=![a',Z',a,Z,F,D,E]
  have hh:=HU uniqueLaw3574 uniqueLaw_standard3574 x
  unfold uniqueLaw3574 at hh
  simp only [embedOpen,Holds,openSub_exact] at hh
  obtain ⟨ha,hb⟩:=canon_maps3574 P x
  rw [ha,hb] at hh
  simp only [canon_atom_exact3574,fiveEnv3574] at hh
  exact hh ⟨h,h'⟩

#print axioms base_atoms_exact3574
#print axioms canon_atom_exact3574
#print axioms std_canon3574
#print axioms emptyLaw_standard3574
#print axioms model_empty3574
#print axioms canon_choice_model3574
#print axioms canon_maps3574
#print axioms uniqueLaw_standard3574
#print axioms canon_model_unique3574
end
end G3510
