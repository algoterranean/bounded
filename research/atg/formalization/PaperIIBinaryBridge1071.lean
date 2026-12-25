import PaperIIBinaryStructure1071
import PaperIIBinaryMagnitude1071
import PaperIISourceFiniteEnv1070
import BinaryPVLiteralGrammar

/-! Exact old-language to binary literal interpretation in the genuine
PCM source model. All Bridge fields are coordinate identities on the
actual source quotient and both old sorts are onto. -/
namespace ATG.PaperII.BinaryBridge1071
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.SourceOldBinding1069 ATG.PaperII.SourceFiniteEnv1070
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071 ATG.PaperII.BinaryMagnitude1071
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVBase
open ATG.GrammarVPVFormation (realizeCode)
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.TwoSorted
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
abbrev Bits:=PaperI.Native.Bits

def zeroRep (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):TRep U g .num:=
  ⟨fun _=>0,cl.emptyName⟩
def oneRep (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):TRep U g .num:=
  ⟨fun _=>1,cl.formed .one (Fin.elim0) (fun j=>Fin.elim0 j)⟩

theorem zero_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):
    (oldModel U g cl).zero=qrep (zeroRep U g cl).1 (zeroRep U g cl).2:=by
  change qapply U g cl (realizeCode .zero) Fin.elim0=_
  have he : (fun j:Fin 0=>qrep (Fin.elim0 j) (Fin.elim0 j)) =
      (Fin.elim0:Fin 0→TCar U g .num):=by funext j;exact Fin.elim0 j
  rw [←he,qapply_closed U g cl _ (cl.formed .zero)]
  rfl

theorem one_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):
    (oldModel U g cl).one=qrep (oneRep U g cl).1 (oneRep U g cl).2:=by
  change qapply U g cl (realizeCode .one) Fin.elim0=_
  have he : (fun j:Fin 0=>qrep (Fin.elim0 j) (Fin.elim0 j)) =
      (Fin.elim0:Fin 0→TCar U g .num):=by funext j;exact Fin.elim0 j
  rw [←he,qapply_closed U g cl _ (cl.formed .one)]
  rfl

def addRep (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(A B:TRep U g .num):TRep U g .num:=
  ⟨fun a=>A.1 a+B.1 a,cl.formed .plus ![A.1,B.1] (by intro j;fin_cases j;exact A.2;exact B.2)⟩
def mulRep (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(A B:TRep U g .num):TRep U g .num:=
  ⟨fun a=>A.1 a*B.1 a,cl.formed .times ![A.1,B.1] (by intro j;fin_cases j;exact A.2;exact B.2)⟩

theorem add_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(A B:TRep U g .num):
    (oldModel U g cl).add (qrep A.1 A.2) (qrep B.1 B.2)=qrep (addRep U g cl A B).1 (addRep U g cl A B).2:=by
  let r:Fin 2→Bits→Nat:=![A.1,B.1]
  have hr:∀ j,TypedRep U g .num (r j):=by intro j;fin_cases j;exact A.2;exact B.2
  change qapply U g cl addOp ![qrep A.1 A.2,qrep B.1 B.2]=_
  have he:![qrep A.1 A.2,qrep B.1 B.2]=(fun j=>qrep (r j) (hr j)):=by funext j;fin_cases j <;>rfl
  rw [he]
  exact qapply_closed U g cl addOp (cl.formed .plus) r hr

theorem mul_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(A B:TRep U g .num):
    (oldModel U g cl).mul (qrep A.1 A.2) (qrep B.1 B.2)=qrep (mulRep U g cl A B).1 (mulRep U g cl A B).2:=by
  let r:Fin 2→Bits→Nat:=![A.1,B.1]
  have hr:∀ j,TypedRep U g .num (r j):=by intro j;fin_cases j;exact A.2;exact B.2
  change qapply U g cl mulOp ![qrep A.1 A.2,qrep B.1 B.2]=_
  have he:![qrep A.1 A.2,qrep B.1 B.2]=(fun j=>qrep (r j) (hr j)):=by funext j;fin_cases j <;>rfl
  rw [he]
  exact qapply_closed U g cl mulOp (cl.formed .times) r hr

theorem old_le_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(A B:TRep U g .num):
    (oldModel U g cl).le (qrep A.1 A.2) (qrep B.1 B.2)↔U.mem (fun x=>A.1 x≤B.1 x):=by
  let N:Nat→TRep U g .num:=fun i=>if i=0 then A else B
  let S:Nat→TRep U g .str:=fun _=>⟨fun _=>⟨[],Or.inl rfl⟩,cl.emptyName⟩
  exact all_old_bounded U g cl (.le (.var 0) (.var 1)) N S

theorem old_bit_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(A:TRep U g .num)(B:TRep U g .str):
    (oldModel U g cl).bit (qrep A.1 A.2) (qrep B.1 B.2)↔U.mem (fun x=>ATG.NonstandardStrings.rawBit (A.1 x) (B.1 x).val):=
  all_old_bounded U g cl (.bit (.var 0) 0) (fun _=>A) (fun _=>B)

theorem structure_zero_eq (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(C:BClosed U g):
    (BinaryStructure1071.model U g C).func .zero Fin.elim0=magnitude U g cl (oldModel U g cl).zero:=by
  rw [zero_coord,magnitude_qrep]
  have he:(Fin.elim0:Fin 0→BCar U g)=(fun j=>bqrep (Fin.elim0 j) (Fin.elim0 j)):=by funext j;exact Fin.elim0 j
  rw [he,func_coord]
  exact (bqrep_eq _ _ _ _).mpr (equ_refl U _)

theorem structure_one_eq (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(C:BClosed U g):
    (BinaryStructure1071.model U g C).func .succ (fun _=>magnitude U g cl (oldModel U g cl).zero)=
      magnitude U g cl (oldModel U g cl).one:=by
  rw [zero_coord,one_coord,magnitude_qrep,magnitude_qrep,func_coord]
  exact (bqrep_eq _ _ _ _).mpr (equ_refl U _)

theorem structure_len_eq (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(C:BClosed U g)(a:BCar U g):
    (BinaryStructure1071.model U g C).func .len (fun _=>a)=magnitude U g cl (numProj U g cl a):=by
  rw [←bchoose_eq a,func_coord]
  let A:TRep U g .str:=⟨fun x=>canonBits (bchoose a x),bchoose_rep a⟩
  change _=magnitude U g cl (numProj U g cl (qrep A.1 A.2))
  rw [length_qrep U g cl A]
  let N:TRep U g .num:=⟨fun x=>(A.1 x).val.length,length_rep U g cl A⟩
  change _=magnitude U g cl (qrep N.1 N.2)
  rw [magnitude_qrep U g cl N]
  apply (bqrep_eq _ _ _ _).mpr
  exact U.mono (fun x _=>(Nat.size_eq_bits_len _).symm) U.whole

theorem structure_add_eq (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(C:BClosed U g)
    (a b:(oldModel U g cl).Num):
    (BinaryStructure1071.model U g C).func .add ![magnitude U g cl a,magnitude U g cl b]=magnitude U g cl ((oldModel U g cl).add a b):=by
  let A:=chooseRep a
  let B:=chooseRep b
  have ha:qrep A.1 A.2=a:=chooseRep_eq a
  have hb:qrep B.1 B.2=b:=chooseRep_eq b
  rw [←ha,←hb,magnitude_qrep,magnitude_qrep,add_coord,magnitude_qrep]
  let r:Fin 2→Bits→Nat:=![A.1,B.1]
  have hr:∀ j,BRep U g (r j):=by intro j;fin_cases j;exact magnitude_represented U g cl A;exact magnitude_represented U g cl B
  have he:![bqrep A.1 (magnitude_represented U g cl A),bqrep B.1 (magnitude_represented U g cl B)]=
      (fun j=>bqrep (r j) (hr j)):=by funext j;fin_cases j <;>rfl
  rw [he,func_coord]
  exact (bqrep_eq _ _ _ _).mpr (equ_refl U _)

theorem structure_mul_eq (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(C:BClosed U g)
    (a b:(oldModel U g cl).Num):
    (BinaryStructure1071.model U g C).func .mul ![magnitude U g cl a,magnitude U g cl b]=magnitude U g cl ((oldModel U g cl).mul a b):=by
  let A:=chooseRep a
  let B:=chooseRep b
  have ha:qrep A.1 A.2=a:=chooseRep_eq a
  have hb:qrep B.1 B.2=b:=chooseRep_eq b
  rw [←ha,←hb,magnitude_qrep,magnitude_qrep,mul_coord,magnitude_qrep]
  let r:Fin 2→Bits→Nat:=![A.1,B.1]
  have hr:∀ j,BRep U g (r j):=by intro j;fin_cases j;exact magnitude_represented U g cl A;exact magnitude_represented U g cl B
  have he:![bqrep A.1 (magnitude_represented U g cl A),bqrep B.1 (magnitude_represented U g cl B)]=
      (fun j=>bqrep (r j) (hr j)):=by funext j;fin_cases j <;>rfl
  rw [he,func_coord]
  exact (bqrep_eq _ _ _ _).mpr (equ_refl U _)

theorem structure_le_eq (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(C:BClosed U g)
    (a b:(oldModel U g cl).Num):
    (BinaryStructure1071.model U g C).le (magnitude U g cl a) (magnitude U g cl b)↔(oldModel U g cl).le a b:=by
  let A:=chooseRep a
  let B:=chooseRep b
  have ha:qrep A.1 A.2=a:=chooseRep_eq a
  have hb:qrep B.1 B.2=b:=chooseRep_eq b
  rw [←ha,←hb,magnitude_qrep,magnitude_qrep,le_coord,old_le_coord]

theorem structure_bit_eq (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(C:BClosed U g)
    (a:(oldModel U g cl).Num)(b:BCar U g):
    (BinaryStructure1071.model U g C).func bitCode ![b,magnitude U g cl a]=magnitude U g cl (oldModel U g cl).one↔
      (oldModel U g cl).bit a (strProj U g cl b):=by
  let A:=chooseRep a
  have ha:qrep A.1 A.2=a:=chooseRep_eq a
  rw [←ha,←bchoose_eq b,magnitude_qrep,one_coord,magnitude_qrep]
  let r:Fin 2→Bits→Nat:=![bchoose b,A.1]
  have hr:∀ j,BRep U g (r j):=by intro j;fin_cases j;exact bchoose_rep b;exact magnitude_represented U g cl A
  have he:![bqrep (bchoose b) (bchoose_rep b),bqrep A.1 (magnitude_represented U g cl A)]=
      (fun j=>bqrep (r j) (hr j)):=by funext j;fin_cases j <;>rfl
  rw [he,func_coord,bqrep_eq]
  let B:TRep U g .str:=⟨fun x=>canonBits (bchoose b x),bchoose_rep b⟩
  change _↔(oldModel U g cl).bit (qrep A.1 A.2) (qrep B.1 B.2)
  rw [old_bit_coord U g cl A B]
  constructor <;> intro h <;>apply U.mono _ h <;>intro x hx
  · change ATG.NonstandardStrings.rawBit (A.1 x) (bchoose b x).bits
    have he:evalCode bitCode ![bchoose b x,A.1 x]=1:=by
      have hh:(fun j=>r j x)= ![bchoose b x,A.1 x]:=by funext j;fin_cases j <;>rfl
      simpa only [hh] using hx
    exact (rawBit_numeric _ _).mpr (by rwa [bitCode_exact] at he)
  · change evalCode bitCode (fun j=>r j x)=1
    have hh:(fun j=>r j x)= ![bchoose b x,A.1 x]:=by funext j;fin_cases j <;>rfl
    rw [hh,bitCode_exact]
    exact (rawBit_numeric _ _).mp hx

def bridge (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(C:BClosed U g):
    Bridge (BinaryStructure1071.model U g C) (oldModel U g cl) where
  num:=numProj U g cl
  str:=strProj U g cl
  mag:=magnitude U g cl
  num_onto:=num_onto U g cl
  str_onto:=str_onto U g cl
  str_inj:=str_inj U g cl
  mag_inj:=magnitude_inj U g cl
  zero_eq:=structure_zero_eq U g cl C
  one_eq:=structure_one_eq U g cl C
  len_num:=structure_len_eq U g cl C
  len_str:=fun _=>rfl
  add_eq:=structure_add_eq U g cl C
  mul_eq:=structure_mul_eq U g cl C
  le_eq:=structure_le_eq U g cl C
  bit_eq:=structure_bit_eq U g cl C

#print axioms zero_coord
#print axioms one_coord
#print axioms add_coord
#print axioms mul_coord
#print axioms old_le_coord
#print axioms old_bit_coord
#print axioms structure_zero_eq
#print axioms structure_one_eq
#print axioms structure_len_eq
#print axioms structure_add_eq
#print axioms structure_mul_eq
#print axioms structure_le_eq
#print axioms structure_bit_eq
end
end ATG.PaperII.BinaryBridge1071
