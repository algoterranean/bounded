import ArenaDecode2609
import ArenaPat2585
namespace ATG.PAResearch.R2617
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585 ATG.PAResearch.R2609 EFNative2545
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

-- Exact physical normalized key lookup used by the original hash-table node.
def KeyLookup (G:ArenaTables A)(K i o l r v:A.α):Prop :=
  ltP A i K∧opAt A P G i=o∧leftAt A P G i=l∧rightAt A P G i=r∧varAt A P G i=v

theorem keyLookup_unique (G:ArenaTables A)(K i j o l r v:A.α)(hn:NoDuplicate A P G K)
    (h:KeyLookup A P G K i o l r v)(h':KeyLookup A P G K j o l r v):i=j:=by
  have hkey:sameKey A P G i j:=
    ⟨h.2.1.trans h'.2.1.symm,h.2.2.1.trans h'.2.2.1.symm,
      h.2.2.2.1.trans h'.2.2.2.1.symm,h.2.2.2.2.trans h'.2.2.2.2.symm⟩
  rcases trichotomy A C0 i j with hlt|he|hgt
  · exact False.elim (hn j h'.1 i hlt ⟨hkey.1.symm,hkey.2.1.symm,hkey.2.2.1.symm,hkey.2.2.2.symm⟩)
  · exact he
  · exact False.elim (hn i h.1 j hgt hkey)

def keyLookupD (K i o l r v:PATerm)(G:Nat→PATerm):DFormula :=
  dand (dlt i K)
    (dand (dbeta (G 0) (G 1) i o)
      (dand (dbeta (G 2) (G 3) i l)
        (dand (dbeta (G 4) (G 5) i r) (dbeta (G 6) (G 7) i v))))

def TableTerms (ρ:A.Env)(G:ArenaTables A)(g:Nat→PATerm):Prop :=
  teval E ρ (g 0)=G.oa∧teval E ρ (g 1)=G.oc∧
  teval E ρ (g 2)=G.la∧teval E ρ (g 3)=G.lc∧
  teval E ρ (g 4)=G.ra∧teval E ρ (g 5)=G.rc∧
  teval E ρ (g 6)=G.va∧teval E ρ (g 7)=G.vc

theorem keyLookupD_eval (ρ:A.Env)(G:ArenaTables A)(g:Nat→PATerm)(K i o l r v:PATerm)
    (hg:TableTerms A P ρ G g):
    feval E ρ (keyLookupD K i o l r v g)↔
      KeyLookup A P G (teval E ρ K) (teval E ρ i) (teval E ρ o) (teval E ρ l) (teval E ρ r) (teval E ρ v):=by
  unfold keyLookupD KeyLookup opAt leftAt rightAt varAt
  simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dbeta_eval E H]
  rcases hg with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  rw [h0,h1,h2,h3,h4,h5,h6,h7]
  exact ⟨fun h=>⟨h.1,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,h.2.2.2.2.symm⟩,
    fun h=>⟨h.1,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,h.2.2.2.2.symm⟩⟩

-- Actual pnode semantics: lookup exact normalized physical keys, not just
-- the desired truth relation. NoDuplicate makes the lookup deterministic.
def PatLookup (G:ArenaTables A)(K:A.α)(env:Nat→A.α):Pat→A.α→Prop
  | .bot,i=>KeyLookup A P G K i (numA A 0) A.zero A.zero A.zero
  | .top,i=>KeyLookup A P G K i (numA A 1) A.zero A.zero A.zero
  | .slot j,i=>i=env j
  | .neg p,i=>∃j,PatLookup G K env p j∧KeyLookup A P G K i (numA A 3) (A.succ j) A.zero A.zero
  | .disj p q,i=>∃j k,PatLookup G K env p j∧PatLookup G K env q k∧
    KeyLookup A P G K i (numA A 4) (A.succ j) (A.succ k) A.zero
  | .conj p q,i=>∃j k,PatLookup G K env p j∧PatLookup G K env q k∧
    KeyLookup A P G K i (numA A 5) (A.succ j) (A.succ k) A.zero
  | .imp p q,i=>∃j k,PatLookup G K env p j∧PatLookup G K env q k∧
    KeyLookup A P G K i (numA A 6) (A.succ j) (A.succ k) A.zero
  | .iff p q,i=>∃j k,PatLookup G K env p j∧PatLookup G K env q k∧
    KeyLookup A P G K i (numA A 7) (A.succ j) (A.succ k) A.zero

theorem patLookup_match (G:ArenaTables A)(K:A.α)(env:Nat→A.α)(p:Pat)(i:A.α)
    (h:PatLookup A P G K env p i):PatMatch A P G K env p i:=by
  induction p generalizing i with
  | bot =>exact PatMatch.bot i h.1 h.2.1
  | top =>exact PatMatch.top i h.1 h.2.1
  | slot j=>change i=env j at h;subst i;exact PatMatch.slot j
  | neg p ih=>
    obtain ⟨j,hj,hk⟩:=h
    exact PatMatch.neg hk.1 hk.2.1 hk.2.2.1 (ih _ hj)
  | disj p q hp hq=>
    obtain ⟨j,k,hj,hk,hi⟩:=h
    exact PatMatch.disj hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 (hp _ hj) (hq _ hk)
  | conj p q hp hq=>
    obtain ⟨j,k,hj,hk,hi⟩:=h
    exact PatMatch.conj hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 (hp _ hj) (hq _ hk)
  | imp p q hp hq=>
    obtain ⟨j,k,hj,hk,hi⟩:=h
    exact PatMatch.imp hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 (hp _ hj) (hq _ hk)
  | iff p q hp hq=>
    obtain ⟨j,k,hj,hk,hi⟩:=h
    exact PatMatch.iff hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 (hp _ hj) (hq _ hk)

theorem patLookup_unique (G:ArenaTables A)(K:A.α)(env:Nat→A.α)
    (hn:NoDuplicate A P G K)(p:Pat)(i j:A.α)
    (h:PatLookup A P G K env p i)(h':PatLookup A P G K env p j):i=j:=by
  induction p generalizing i j with
  | bot=>exact keyLookup_unique A P G K i j _ _ _ _ hn h h'
  | top=>exact keyLookup_unique A P G K i j _ _ _ _ hn h h'
  | slot k=>exact h.trans h'.symm
  | neg p ih=>
    obtain ⟨a,ha,hk⟩:=h
    obtain ⟨b,hb,hk'⟩:=h'
    have he:=ih _ _ ha hb
    subst b
    exact keyLookup_unique A P G K i j _ _ _ _ hn hk hk'
  | disj p q hp hq | conj p q hp hq | imp p q hp hq | iff p q hp hq=>
    obtain ⟨a,b,ha,hb,hk⟩:=h
    obtain ⟨a',b',ha',hb',hk'⟩:=h'
    have hA:=hp _ _ ha ha'
    have hB:=hq _ _ hb hb'
    subst a';subst b'
    exact keyLookup_unique A P G K i j _ _ _ _ hn hk hk'

-- For actual finite rule patterns (only slots 0..2), environment is
-- represented by three concrete numeric node IDs, not an external oracle.
def env3 (e0 e1 e2:A.α):Nat→A.α
  | 0=>e0 | 1=>e1 | 2=>e2 | _=>A.zero

def slotT : Nat→PATerm
  | 0=>.var 2 | 1=>.var 3 | 2=>.var 4 | _=>.zero

def patEnv (G:ArenaTables A)(K e0 e1 e2 i:A.α):A.Env :=
  push i (push K (push e0 (push e1 (push e2 (tableEnv A G)))))

-- free i,K,e0,e1,e2,G fields. Bind j or j,k and recursively substitute
-- child index while preserving the same global arena/environments.
def unarySub : TS
  | 0=>.var 0 | j+1=>.var (j+2)
def binLeftSub : TS
  | 0=>.var 1 | j+1=>.var (j+3)
def binRightSub : TS
  | 0=>.var 0 | j+1=>.var (j+3)

def keyAt (shift op:Nat)(l r v:PATerm):DFormula :=
  keyLookupD (.var (shift+1)) (.var shift) (numT op) l r v (fun j=>.var (j+shift+5))

def patLookupD : Pat→DFormula
  | .bot=>keyAt 0 0 .zero .zero .zero
  | .top=>keyAt 0 1 .zero .zero .zero
  | .slot j=>.eq (.var 0) (slotT j)
  | .neg p=>.ex (dand (substF unarySub (patLookupD p)) (keyAt 1 3 (.succ (.var 0)) .zero .zero))
  | .disj p q=>.ex (.ex (dand (substF binLeftSub (patLookupD p))
      (dand (substF binRightSub (patLookupD q)) (keyAt 2 4 (.succ (.var 1)) (.succ (.var 0)) .zero))))
  | .conj p q=>.ex (.ex (dand (substF binLeftSub (patLookupD p))
      (dand (substF binRightSub (patLookupD q)) (keyAt 2 5 (.succ (.var 1)) (.succ (.var 0)) .zero))))
  | .imp p q=>.ex (.ex (dand (substF binLeftSub (patLookupD p))
      (dand (substF binRightSub (patLookupD q)) (keyAt 2 6 (.succ (.var 1)) (.succ (.var 0)) .zero))))
  | .iff p q=>.ex (.ex (dand (substF binLeftSub (patLookupD p))
      (dand (substF binRightSub (patLookupD q)) (keyAt 2 7 (.succ (.var 1)) (.succ (.var 0)) .zero))))

theorem keyAt_zero (G:ArenaTables A)(K e0 e1 e2 i:A.α)(op:Nat):
    feval E (patEnv A G K e0 e1 e2 i) (keyAt 0 op .zero .zero .zero)↔
    KeyLookup A P G K i (numA A op) A.zero A.zero A.zero:=by
  unfold keyAt
  rw [keyLookupD_eval A P _ G _ _ _ _ _ _ _ (by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)]
  rw [numT_eval A P]
  rfl

theorem keyAt_unary (G:ArenaTables A)(K e0 e1 e2 i j:A.α):
    feval E (push j (patEnv A G K e0 e1 e2 i)) (keyAt 1 3 (.succ (.var 0)) .zero .zero)↔
    KeyLookup A P G K i (numA A 3) (A.succ j) A.zero A.zero:=by
  unfold keyAt
  rw [keyLookupD_eval A P _ G _ _ _ _ _ _ _ (by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)]
  rw [numT_eval A P]
  rfl

theorem keyAt_binary (G:ArenaTables A)(K e0 e1 e2 i j k:A.α)(op:Nat):
    feval E (push k (push j (patEnv A G K e0 e1 e2 i)))
      (keyAt 2 op (.succ (.var 1)) (.succ (.var 0)) .zero)↔
    KeyLookup A P G K i (numA A op) (A.succ j) (A.succ k) A.zero:=by
  unfold keyAt
  rw [keyLookupD_eval A P _ G _ _ _ _ _ _ _ (by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)]
  rw [numT_eval A P]
  rfl

theorem patLookupD_eval (G:ArenaTables A)(K e0 e1 e2:A.α)(p:Pat)(i:A.α):
    feval E (patEnv A G K e0 e1 e2 i) (patLookupD p)↔
      PatLookup A P G K (env3 A e0 e1 e2) p i:=by
  induction p generalizing i with
  | bot=>exact keyAt_zero A P G K e0 e1 e2 i 0
  | top=>exact keyAt_zero A P G K e0 e1 e2 i 1
  | slot j=>rcases j with _|_|_|j <;> rfl
  | neg p ih=>
    change (∃j,feval E (push j (patEnv A G K e0 e1 e2 i)) (dand _ _))↔_
    have hm(j:A.α):Arithmetic.envT E (push j (patEnv A G K e0 e1 e2 i)) unarySub=
      patEnv A G K e0 e1 e2 j:=by funext n;cases n <;> rfl
    simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,hm,ih,keyAt_unary A P]
    rfl
  | disj p q hp hq | conj p q hp hq | imp p q hp hq | iff p q hp hq=>
    change (∃j k,feval E (push k (push j (patEnv A G K e0 e1 e2 i))) (dand _ _))↔_
    have hm(j k:A.α):Arithmetic.envT E (push k (push j (patEnv A G K e0 e1 e2 i))) binLeftSub=
      patEnv A G K e0 e1 e2 j:=by funext n;cases n <;> rfl
    have hn(j k:A.α):Arithmetic.envT E (push k (push j (patEnv A G K e0 e1 e2 i))) binRightSub=
      patEnv A G K e0 e1 e2 k:=by funext n;cases n <;> rfl
    simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,hm,hn,hp,hq,keyAt_binary A P]
    rfl

#print axioms keyLookup_unique
#print axioms keyLookupD_eval
#print axioms patLookup_match
#print axioms patLookup_unique
#print axioms patLookupD_eval
end ATG.PAResearch.R2617
