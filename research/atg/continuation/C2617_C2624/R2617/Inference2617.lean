import RecordWire2617
import ArenaProof2585
namespace ATG.PAResearch.R2617
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585
open ATG.PAResearch.R2601 ATG.PAResearch.R2609 EFNative2545
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def patArgs (i K e0 e1 e2:PATerm)(g:Nat→PATerm):TS
  | 0=>i | 1=>K | 2=>e0 | 3=>e1 | 4=>e2 | j+5=>g j

def patAt (p:Pat)(i K e0 e1 e2:PATerm)(g:Nat→PATerm):DFormula :=
  substF (patArgs i K e0 e1 e2 g) (patLookupD p)

theorem patAt_eval (ρ:A.Env)(p:Pat)(G:ArenaTables A)(i K e0 e1 e2:PATerm)(g:Nat→PATerm)
    (hg:∀j,teval E ρ (g j)=tableEnv A G j):
    feval E ρ (patAt p i K e0 e1 e2 g)↔PatLookup A P G (teval E ρ K)
      (env3 A (teval E ρ e0) (teval E ρ e1) (teval E ρ e2)) p (teval E ρ i):=by
  unfold patAt
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT E ρ (patArgs i K e0 e1 e2 g)=
    patEnv A G (teval E ρ K) (teval E ρ e0) (teval E ρ e1) (teval E ρ e2) (teval E ρ i):=by
    funext j;rcases j with _|_|_|_|_|j <;> try rfl
    exact hg j
  rw [hm]
  exact patLookupD_eval A P G _ _ _ _ p _

def PremLookup (G:ArenaTables A)(K la lc i:A.α)(env:Nat→A.α):List Pat→List A.α→Prop
  | [],[]=>True
  | p::ps,j::js=>ltP A j i∧PatLookup A P G K env p (lineAt A P la lc j)∧PremLookup G K la lc i env ps js
  | _,_=>False

theorem premLookup_mem (G:ArenaTables A)(K la lc i:A.α)(env:Nat→A.α)(ps:List Pat)(js:List A.α)
    (h:PremLookup A P G K la lc i env ps js):
    ∀p∈ps,∃j,ltP A j i∧PatMatch A P G K env p (lineAt A P la lc j):=by
  induction ps generalizing js with
  | nil=>simp
  | cons p ps ih=>
    cases js with
    | nil=>exact False.elim h
    | cons j js=>
      obtain ⟨hj,hm,ht⟩:=h
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨j,hj,patLookup_match A P G K env _ _ hm⟩
      · exact ih _ ht _ hq

def premLookupD (K la lc i e0 e1 e2:PATerm)(g:Nat→PATerm):List Pat→List PATerm→DFormula
  | [],[]=>(.eq .zero .zero)
  | p::ps,j::js=>dand (dlt j i)
      (dand (.ex (dand (dbeta (liftT la) (liftT lc) (liftT j) (.var 0))
          (patAt p (.var 0) (liftT K) (liftT e0) (liftT e1) (liftT e2) (fun n=>liftT (g n)))))
        (premLookupD K la lc i e0 e1 e2 g ps js))
  | _,_=>(.neg (.eq .zero .zero))

theorem premLookupD_eval (ρ:A.Env)(G:ArenaTables A)(K la lc i e0 e1 e2:PATerm)(g:Nat→PATerm)
    (ps:List Pat)(js:List PATerm)(hg:∀j,teval E ρ (g j)=tableEnv A G j):
    feval E ρ (premLookupD K la lc i e0 e1 e2 g ps js)↔
      PremLookup A P G (teval E ρ K) (teval E ρ la) (teval E ρ lc) (teval E ρ i)
        (env3 A (teval E ρ e0) (teval E ρ e1) (teval E ρ e2)) ps (js.map (teval E ρ)):=by
  induction ps generalizing js with
  | nil=>cases js <;> simp [premLookupD,PremLookup,Arithmetic.feval]
  | cons p ps ih=>
    cases js with
    | nil=>simp [premLookupD,PremLookup,Arithmetic.feval]
    | cons j js=>
      simp only [List.map_cons,premLookupD,PremLookup]
      rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dand_eval]
      rw [ih]
      have he:feval E ρ (.ex (dand (dbeta (liftT la) (liftT lc) (liftT j) (.var 0))
          (patAt p (.var 0) (liftT K) (liftT e0) (liftT e1) (liftT e2) (fun n=>liftT (g n)))))↔
          PatLookup A P G (teval E ρ K) (env3 A (teval E ρ e0) (teval E ρ e1) (teval E ρ e2)) p
            (lineAt A P (teval E ρ la) (teval E ρ lc) (teval E ρ j)):=by
        change (∃x,feval E _ (dand _ _))↔_
        have hh(x:A.α):∀k,teval E (push x ρ) (liftT (g k))=tableEnv A G k:=by
          intro k;rw [Arithmetic.liftT_eval];exact hg k
        simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.liftT_eval,
          patAt_eval A P _ _ G _ _ _ _ _ _ (hh _)]
        constructor
        · rintro ⟨x,hx,hp⟩
          change x=lineAt A P (teval E ρ la) (teval E ρ lc) (teval E ρ j) at hx
          subst x
          exact hp
        · intro hp;exact ⟨_,rfl,hp⟩
      rw [he]
      rfl

-- Metadata bounds at each actual environment slot and output node.
def BoundedNode (K mvA mvC n j:A.α):Prop :=
  ltP A j K∧leP A (beta E mvA mvC (A.succ j)) n

def boundNodeD (K mvA mvC n j:PATerm):DFormula :=
  dand (dlt j K)
    (.ex (dand (dbeta (liftT mvA) (liftT mvC) (.succ (liftT j)) (.var 0))
               (dle (.var 0) (liftT n))))

theorem boundNodeD_eval (ρ:A.Env)(K mvA mvC n j:PATerm):
    feval E ρ (boundNodeD K mvA mvC n j)↔
     BoundedNode A P (teval E ρ K) (teval E ρ mvA) (teval E ρ mvC) (teval E ρ n) (teval E ρ j):=by
  unfold boundNodeD BoundedNode
  rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
  change (_∧∃z,feval E (push z ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H,Arithmetic.teval,Arithmetic.liftT_eval]
  exact ⟨fun ⟨h,z,hz,hb⟩=>⟨h,hz ▸ hb⟩,fun ⟨h,hb⟩=>⟨h,_,rfl,hb⟩⟩

def allBoundsD (K mvA mvC n:PATerm):List PATerm→DFormula
  | []=>(.eq .zero .zero)
  | j::js=>dand (boundNodeD K mvA mvC n j) (allBoundsD K mvA mvC n js)

theorem allBoundsD_eval (ρ:A.Env)(K mvA mvC n:PATerm)(js:List PATerm):
    feval E ρ (allBoundsD K mvA mvC n js)↔
      ∀j∈js.map (teval E ρ),BoundedNode A P (teval E ρ K) (teval E ρ mvA) (teval E ρ mvC) (teval E ρ n) j:=by
  induction js with
  | nil=>simp [allBoundsD,Arithmetic.feval]
  | cons j js ih=>simp [allBoundsD,Arithmetic.dand_eval,boundNodeD_eval A P,ih]

def SizeUpdate (szA szC out total next cap:A.α):Prop :=
  next=A.add total (beta E szA szC (A.succ out))∧leP A next cap

def sizeUpdateD (szA szC out total next cap:PATerm):DFormula :=
  .ex (dand (dbeta (liftT szA) (liftT szC) (.succ (liftT out)) (.var 0))
    (dand (.eq (liftT next) (.add (liftT total) (.var 0)))
      (dle (liftT next) (liftT cap))))

theorem sizeUpdateD_eval (ρ:A.Env)(szA szC out total next cap:PATerm):
    feval E ρ (sizeUpdateD szA szC out total next cap)↔
      SizeUpdate A P (teval E ρ szA) (teval E ρ szC) (teval E ρ out) (teval E ρ total) (teval E ρ next) (teval E ρ cap):=by
  unfold sizeUpdateD SizeUpdate
  change (∃z,feval E (push z ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H,Arithmetic.feval,Arithmetic.teval,Arithmetic.liftT_eval]
  constructor
  · rintro ⟨z,hz,h⟩
    change z=beta E (teval E ρ szA) (teval E ρ szC) (A.succ (teval E ρ out)) at hz
    exact hz ▸ h
  · intro h;exact ⟨_,rfl,h⟩

-- One complete ordinary (non-extension) physical inference record.
def InferenceRecord (G:ArenaTables A)(K w b u e out lineN n cap total next la lc szA szC mvA mvC p0 p1 e0 e1 e2:A.α)
    (r:Nat)(hr:r<rules.size):Prop :=
  ReadVals A P w b u (recordVals A r hr out p0 p1 e0 e1 e2) e∧
  (∀j∈[e0,e1,e2].take rules[r].1,BoundedNode A P K mvA mvC n j)∧
  PremLookup A P G K la lc lineN (env3 A e0 e1 e2) rules[r].2.1 ([p0,p1].take rules[r].2.1.length)∧
  PatLookup A P G K (env3 A e0 e1 e2) rules[r].2.2 out∧
  BoundedNode A P K mvA mvC n out∧SizeUpdate A P szA szC out total next cap

theorem inferenceRecord_source (G:ArenaTables A)(K w b u e out lineN n cap total next la lc szA szC mvA mvC p0 p1 e0 e1 e2:A.α)
    (r:Nat)(hr:r<rules.size)
    (h:InferenceRecord A P G K w b u e out lineN n cap total next la lc szA szC mvA mvC p0 p1 e0 e1 e2 r hr)
    (ho:lineAt A P la lc lineN=out):NativeRuleRow A P G K la lc lineN:=by
  refine ⟨r,hr,env3 A e0 e1 e2,?_,?_⟩
  · rw [ho]
    exact patLookup_match A P G K _ _ _ h.2.2.2.1
  · exact premLookup_mem A P G K la lc lineN _ _ _ h.2.2.1

#print axioms premLookup_mem
#print axioms boundNodeD_eval
#print axioms inferenceRecord_source

-- w,b,u,end,out,lineN,n,cap,total,next,K,la,lc,szA,szC,mvA,mvC,
-- p0,p1,e0,e1,e2, then the eight physical arena descriptors.
def inferenceEnv (G:ArenaTables A)(K w b u e out lineN n cap total next la lc szA szC mvA mvC p0 p1 e0 e1 e2:A.α):A.Env
  | 0 => w| 1 => b| 2 => u| 3 => e| 4 => out| 5 => lineN| 6 => n| 7 => cap| 8 => total| 9 => next
  | 10 => K| 11 => la| 12 => lc| 13 => szA| 14 => szC| 15 => mvA| 16 => mvC
  | 17 => p0| 18 => p1| 19 => e0| 20 => e1| 21 => e2| j+22=>tableEnv A G j

def inferenceD (r:Nat)(hr:r<rules.size):DFormula :=
  dand (inferenceWireD r hr (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
    (.var 17) (.var 18) (.var 19) (.var 20) (.var 21))
  (dand (allBoundsD (.var 10) (.var 15) (.var 16) (.var 6)
      ([.var 19,.var 20,.var 21].take rules[r].1))
    (dand (premLookupD (.var 10) (.var 11) (.var 12) (.var 5) (.var 19) (.var 20) (.var 21)
          (fun j=>.var (j+22)) rules[r].2.1 ([.var 17,.var 18].take rules[r].2.1.length))
      (dand (patAt rules[r].2.2 (.var 4) (.var 10) (.var 19) (.var 20) (.var 21) (fun j=>.var (j+22)))
        (dand (boundNodeD (.var 10) (.var 15) (.var 16) (.var 6) (.var 4))
          (sizeUpdateD (.var 13) (.var 14) (.var 4) (.var 8) (.var 9) (.var 7))))))

theorem inferenceD_eval (G:ArenaTables A)(K w b u e out lineN n cap total next la lc szA szC mvA mvC p0 p1 e0 e1 e2:A.α)(r:Nat)(hr:r<rules.size):
    feval E (inferenceEnv A G K w b u e out lineN n cap total next la lc szA szC mvA mvC p0 p1 e0 e1 e2) (inferenceD r hr)↔
      InferenceRecord A P G K w b u e out lineN n cap total next la lc szA szC mvA mvC p0 p1 e0 e1 e2 r hr:=by
  unfold inferenceD InferenceRecord
  let ρ:=inferenceEnv A G K w b u e out lineN n cap total next la lc szA szC mvA mvC p0 p1 e0 e1 e2
  have hg:∀j,teval E ρ (.var (j+22))=tableEnv A G j:=by intro j;rfl
  simp only [Arithmetic.dand_eval,inferenceWireD_eval A P,allBoundsD_eval A P,
    boundNodeD_eval A P,sizeUpdateD_eval A P,List.map_take,List.map_cons,List.map_nil]
  have hpre:=premLookupD_eval A P ρ G (.var 10) (.var 11) (.var 12) (.var 5) (.var 19) (.var 20) (.var 21)
    (fun j=>.var (j+22)) rules[r].2.1 ([.var 17,.var 18].take rules[r].2.1.length) hg
  have hout:=patAt_eval A P ρ rules[r].2.2 G (.var 4) (.var 10) (.var 19) (.var 20) (.var 21) (fun j=>.var (j+22)) hg
  have hjs:List.map (teval E ρ) ([.var 17,.var 18].take rules[r].2.1.length)=
    [p0,p1].take rules[r].2.1.length:=by simp [ρ,inferenceEnv,Arithmetic.teval]
  rw [hjs] at hpre
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨h1,h2,hpre.mp h3,hout.mp h4,h5,h6⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨h1,h2,hpre.mpr h3,hout.mpr h4,h5,h6⟩

#print axioms premLookupD_eval
#print axioms sizeUpdateD_eval
#print axioms inferenceD_eval
end ATG.PAResearch.R2617
