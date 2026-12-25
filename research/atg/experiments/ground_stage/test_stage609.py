"""Mutation controls for independent finite ground-CNF audit."""
from pathlib import Path
import copy,json
from stage609 import audit
from provenance601 import Invalid
d=Path(__file__).parent
m=json.loads((d/'arithmetic596.json').read_text())
s=json.loads((d/'arithmetic597_stage/stage.json').read_text())
def pick(st,k):return next(c for c in st['clauses'] if c['provenance']['kind']==k)
def reject(name,change):
    z=copy.deepcopy(s);change(z)
    try:audit(m,z)
    except (Invalid,ValueError,KeyError) as e:print('REJECT',name,str(e))
    else:raise AssertionError(name)
reject('transitivity sign reversed',lambda z:pick(z,'eq_transitive')['lits'].__setitem__(0,-pick(z,'eq_transitive')['lits'][0]))
reject('function congruence conclusion reversed',lambda z:pick(z,'function_congruence')['lits'].__setitem__(-1,-pick(z,'function_congruence')['lits'][-1]))
reject('root sign reversed',lambda z:pick(z,'root')['lits'].__setitem__(0,-pick(z,'root')['lits'][0]))
reject('gate local definition inequivalence',lambda z:pick(z,'definition')['lits'].__setitem__(0,-pick(z,'definition')['lits'][0]))
reject('missing term',lambda z:z['terms'].pop())
reject('missing transitivity clause',lambda z:(z['clauses'].remove(pick(z,'eq_transitive')),[c.update(id=i) for i,c in enumerate(z['clauses'],1)]))
