import PaperIIBinarySourceInduction1071
import PaperIIBinarySharpSAT1071

/-! Literal sharply bounded coordinate transfer and ordinary induction on
the actual source quotient. Its search uses bit-length bounded indices;
its ordinary induction counterexample is found by formed bisection. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
namespace ATG.PaperII.BinarySourceSharp1071
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071 ATG.PaperII.BinarySourceTerms1071
open ATG.PaperII.BinarySourceInduction1071
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
open ATG.BinaryPVInheritedInduction ATG.BinaryPVProof
open ATG.BinaryPVSharpSearch1071 ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCNCompiler (boolNum_true boolNum_false)
noncomputable section
abbrev Bits:=PaperI.Native.Bits

theorem bound_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}
    (t:Term n)(r:Fin n→Bits→Nat)(hr:∀ j,BRep U g (r j))(y:Bits→Nat)(hy:BRep U g y):
    (model U g C).le (bqrep y hy) (value (model U g C) (len t) (benv U g C r hr))↔
      U.mem (fun a=>y a≤(evalTerm t (fun j=>r j a)).size):=by
  rw [value_coord]
  exact le_coord U g C _ _ _ _

def selTerm {n:Nat}(p:Sharp (n+1))(t:Term n):Term n:=
  predT (searchTerm (.compose (sharpTest p)) (inclusiveClock t))

theorem selTerm_spec {n:Nat}(p:Sharp (n+1))(t:Term n)(x:Args n)
    (h:∃ j≤(evalTerm t x).size,Holds standardStructure (extend j x) (bEmbed (sharpB p))):
    evalTerm (selTerm p t) x≤(evalTerm t x).size ∧
      Holds standardStructure (extend (evalTerm (selTerm p t) x) x) (bEmbed (sharpB p)):=by
  unfold selTerm predT
  rw [show evalTerm (.app predCode (fun _=>searchTerm (.compose (sharpTest p)) (inclusiveClock t))) x=
    evalCode predCode (fun _=>evalTerm (searchTerm (.compose (sharpTest p)) (inclusiveClock t)) x) by rfl,
    pred_exact,searchTerm_exact,inclusiveClock_exact]
  let k:Nat:=(evalTerm t x).size+1
  let z:=selectStage (.compose (sharpTest p)) x k
  have hS:=selectStage_spec (.compose (sharpTest p)) x k
  have hn:z≠0:=by
    intro hz
    obtain ⟨j,hj,hjP⟩:=h
    have he:evalCode (.compose (sharpTest p)) (push j x)≠0:=by
      change evalTerm (sharpTest p) _≠0
      rw [sharpTest_exact]
      exact fun he=>(boolNum_false _).mp he hjP
    exact (hS.2.1.mp hz) ⟨j,by dsimp [k];omega,he⟩
  have hp:=hS.2.2 hn
  change evalTerm (sharpTest p) (push (z-1) x)≠0 at hp
  rw [sharpTest_exact] at hp
  have hB:z≤k:=hS.1
  change z-1≤(evalTerm t x).size ∧ Holds standardStructure (extend (z-1) x) (bEmbed (sharpB p))
  change z≤k at hB
  exact ⟨by dsimp [k] at hB;omega,Classical.byContradiction (fun h=>hp ((boolNum_false _).mpr h))⟩

theorem exists_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}
    (t:Term n)(p:Sharp (n+1))(hp:Coord U g C (bEmbed (sharpB p))):
    Coord U g C (bEmbed (.someLE (len t) (sharpB p))):=by
  intro r hr
  rw [some_sem]
  constructor
  · rintro ⟨Y,hY,h⟩
    let y:=bchoose Y
    have hy:=bchoose_rep Y
    rw [←bchoose_eq Y] at hY h
    have hb:=(bound_coord U g C t r hr y hy).mp hY
    rw [←rpush_env] at h
    have hh:=(hp _ _).mp h
    apply U.mono _ (U.inter hb hh)
    intro a ha
    apply (some_sem standardStructure _ _ _).mpr
    exact ⟨y a,by rw [standard_value];exact ha.1,by simpa only [rpush_at] using ha.2⟩
  · intro h
    let y:=fun a=>evalTerm (selTerm p t) (fun j=>r j a)
    have hy:BRep U g y:=term_rep U g C (selTerm p t) r hr
    have hh:=U.mono (fun a ha=>selTerm_spec p t (fun j=>r j a) (by
      obtain ⟨j,hj,hp⟩:=(some_sem standardStructure _ _ _).mp ha
      rw [standard_value] at hj
      exact ⟨j,hj,hp⟩)) h
    refine ⟨bqrep y hy,(bound_coord U g C t r hr y hy).mpr (U.mono (fun _ h=>h.1) hh),?_⟩
    rw [←rpush_env]
    apply (hp _ _).mpr
    exact U.mono (fun a h=>by simpa only [rpush_at] using h.2) hh

theorem sharp_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}(p:Sharp n):
    Coord U g C (bEmbed (sharpB p)):=by
  induction p with
  | openF p=>exact open_coord_std U g C p
  | not p hp=>intro r hr;simp only [sharpB,bEmbed,Holds,hp r hr,ATG.PaperII.BoundedSearchTransfer.complement_iff]
  | and p q hp hq=>
    intro r hr;simp only [sharpB,bEmbed,Holds,hp r hr,hq r hr]
    exact ⟨fun h=>U.inter h.1 h.2,fun h=>⟨U.mono (fun _ h=>h.1) h,U.mono (fun _ h=>h.2) h⟩⟩
  | or p q hp hq=>
    intro r hr;simp only [sharpB,bEmbed,Holds,hp r hr,hq r hr]
    exact ⟨fun h=>h.elim (fun ha=>U.mono (fun _ x=>Or.inl x) ha) (fun hb=>U.mono (fun _ x=>Or.inr x) hb),U.split⟩
  | imp p q hp hq=>intro r hr;simp only [sharpB,bEmbed,Holds,hp r hr,hq r hr];exact ATG.PaperII.LiteralVPVSourceHull.large_imp U _ _
  | someLen t p hp=>exact exists_coord U g C t p hp
  | allLen t p hp=>
    have hneg:Coord U g C (bEmbed (sharpB (.not p))) := by
      intro r hr
      simp only [sharpB,bEmbed,Holds,hp r hr,ATG.PaperII.BoundedSearchTransfer.complement_iff]
    have hE:=exists_coord U g C t (.not p) hneg
    intro r hr
    have dual (M:Structure)(x:Env M _) :
      Holds M x (bEmbed (sharpB (.allLen t p)))↔¬Holds M x (bEmbed (sharpB (.someLen t (.not p)))):=by
      simp only [sharpB,all_sem,some_sem,bEmbed,Holds]
      push_neg
      rfl
    rw [dual]
    change (¬Holds (model U g C) (benv U g C r hr) (bEmbed (.someLE (len t) (sharpB (.not p)))))↔_
    rw [hE r hr,←ATG.PaperII.BoundedSearchTransfer.complement_iff]
    constructor <;> intro h <;> apply U.mono _ h <;> intro a ha
    · exact (dual _ _).mpr ha
    · exact (dual _ _).mp ha

theorem sharp_ordinary (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}
    (p:Sharp (n+1))(x:Env (model U g C) n):
    Holds (model U g C) x (ordinaryIND (sharpB p)):=by
  let P:=model U g C
  intro h0 hs
  have hb:Holds P (extend (P.func .zero Fin.elim0) x) (bEmbed (sharpB p)):=by
    have h:=(holds_instance P (bEmbed (sharpB p)) z x).mp h0
    rwa [BinaryPVGrammarIndependence.zero_value] at h
  refine induction_of_witness U g C (bEmbed (sharpB p)) (sharp_coord U g C p)
    (BinaryPVBisectionWitness1071.witness (.compose (sharpTest p))) idCode .succ ?_ x hb ?_
  · intro xs y ha hy
    have h0:evalCode (.compose (sharpTest p)) (push 0 xs)≠0:=by
      change evalTerm (sharpTest p) _≠0;rw [sharpTest_exact]
      exact fun h=>(boolNum_false _).mp h ha
    have hn:evalCode (.compose (sharpTest p)) (push y xs)=0:=by
      change evalTerm (sharpTest p) _=0;rw [sharpTest_exact]
      exact (boolNum_false _).mpr hy
    obtain ⟨_,hgood,hbad⟩:=BinaryPVBisectionWitness1071.witness_spec (.compose (sharpTest p)) y xs h0 hn
    change evalTerm (sharpTest p) _≠0 at hgood
    change evalTerm (sharpTest p) _=0 at hbad
    rw [sharpTest_exact] at hgood hbad
    exact ⟨Classical.byContradiction (fun h=>hgood ((boolNum_false _).mpr h)),(boolNum_false _).mp hbad⟩
  · intro w hw
    have hId:P.func idCode (fun _=>w)=w:=by
      have h:=func_coord U g C idCode (fun _=>bchoose w) (fun _=>bchoose_rep w)
      rw [bchoose_eq w] at h
      exact h.trans (bchoose_eq w)
    rw [hId] at hw
    have h:=(holds_subst P _ _ _).mp (hs w hw)
    rwa [successor_env] at h

theorem sharp_surjective {n:Nat}{p:BForm n}(hp:ATG.PaperII.BinarySharpSAT1071.Sharp p):
    ∃ q:Sharp n,sharpB q=p:=by
  induction hp with
  | openF p=>exact ⟨.openF p,rfl⟩
  | not h ih=>obtain ⟨p,rfl⟩:=ih;exact ⟨.not p,rfl⟩
  | and h k ih ik=>obtain ⟨p,rfl⟩:=ih;obtain ⟨q,rfl⟩:=ik;exact ⟨.and p q,rfl⟩
  | or h k ih ik=>obtain ⟨p,rfl⟩:=ih;obtain ⟨q,rfl⟩:=ik;exact ⟨.or p q,rfl⟩
  | imp h k ih ik=>obtain ⟨p,rfl⟩:=ih;obtain ⟨q,rfl⟩:=ik;exact ⟨.imp p q,rfl⟩
  | someLen t h ih=>obtain ⟨p,rfl⟩:=ih;exact ⟨.someLen t p,rfl⟩
  | allLen t h ih=>obtain ⟨p,rfl⟩:=ih;exact ⟨.allLen t p,rfl⟩

theorem source_sharp_IND (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)
    {n:Nat}(p:BForm (n+1))(hp:ATG.PaperII.BinarySharpSAT1071.Sharp p)
    (x:Env (model U g C) n):Holds (model U g C) x (ordinaryIND p):=by
  obtain ⟨q,rfl⟩:=sharp_surjective hp
  exact sharp_ordinary U g C q x

#print axioms exists_coord
#print axioms sharp_coord
#print axioms sharp_ordinary
#print axioms source_sharp_IND
end
end ATG.PaperII.BinarySourceSharp1071
