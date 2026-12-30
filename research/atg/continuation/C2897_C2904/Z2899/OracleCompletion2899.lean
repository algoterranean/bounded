import Std
namespace Z2899
universe u v w
variable {Q:Type u} {A:Type v} [DecidableEq Q]

def lookup : List (Q×A) → Q → Option A
  | [],_ => none
  | (q,a)::rest,x => if x=q then some a else lookup rest x

theorem lookup_mem {d:List (Q×A)}{q:Q}{a:A}(h:lookup d q=some a):
    (q,a)∈d := by
  induction d with
  | nil => simp [lookup] at h
  | cons x xs ih =>
    obtain ⟨q',a'⟩:=x
    by_cases he:q=q'
    · subst q'
      simp [lookup] at h
      subst a'
      simp
    · simp [lookup,he] at h
      exact List.mem_cons_of_mem _ (ih h)

def extendOracle (base:Q→A)(d:List (Q×A))(q:Q):A :=
  (lookup d q).getD (base q)

theorem extension_valid (valid:Q→A→Prop)(base:Q→A)(d:List (Q×A))
    (hbase:∀ q,valid q (base q))(hd:∀ q a,(q,a)∈d→valid q a):
    ∀ q,valid q (extendOracle base d q) := by
  intro q
  cases h:lookup d q with
  | none => simpa [extendOracle,h] using hbase q
  | some a => simpa [extendOracle,h] using hd q a (lookup_mem h)

theorem extension_agrees (base:Q→A)(d:List (Q×A))(q:Q)(a:A)
    (h:lookup d q=some a):extendOracle base d q=a := by
  simp [extendOracle,h]

-- A finite deterministic execution tree: query nodes branch on returned
-- answer. A trace accepted by the memoized graph is reproduced by a
-- total extension. No assumption of a single fixed approximate oracle.
inductive Program (Q:Type u)(A:Type v)(R:Type w) where
  | done (r:R)
  | query (q:Q) (next:A→Program Q A R)

def run (oracle:Q→A):Program Q A R→R
  | .done r=>r
  | .query q next=>run oracle (next (oracle q))

def replay (d:List (Q×A)):Program Q A R→Option R
  | .done r=>some r
  | .query q next=>
    match lookup d q with
    | none=>none
    | some a=>replay d (next a)

theorem replay_agrees (base:Q→A)(d:List (Q×A))(p:Program Q A R)(r:R)
    (h:replay d p=some r):run (extendOracle base d) p=r := by
  induction p with
  | done t => simpa [replay,run] using Option.some.inj h
  | query q next ih =>
    cases he:lookup d q with
    | none => simp [replay,he] at h
    | some a =>
      have h':replay d (next a)=some r:=by simpa [replay,he] using h
      simp only [run,extension_agrees base d q a he]
      exact ih a h'

theorem herbrand_valid_selection (valid:Q→A→Prop)(base:Q→A)
    (d:List (Q×A))(ps:List (Program Q A R))(check:R→Prop)
    (hbase:∀ q,valid q (base q))(hd:∀ q a,(q,a)∈d→valid q a)
    (hHer:∀ oracle:Q→A,(∀ q,valid q (oracle q))→∃ p∈ps, check (run oracle p))
    (hReplay:∀ p∈ps,∃ r,replay d p=some r):
    ∃ p∈ps,∃ r,replay d p=some r∧check r := by
  obtain ⟨p,hp,hc⟩:=hHer (extendOracle base d) (extension_valid valid base d hbase hd)
  obtain ⟨r,hr⟩:=hReplay p hp
  exact ⟨p,hp,r,hr,replay_agrees base d p r hr ▸ hc⟩

#print axioms lookup_mem
#print axioms extension_valid
#print axioms extension_agrees
#print axioms replay_agrees
#print axioms herbrand_valid_selection
end Z2899
