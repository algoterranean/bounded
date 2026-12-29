from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2145_C2152/Z2147/extract.py'))
b=Path('/tmp/Z2147-base.lean').read_text()
b+='\n'+(p.parents[2]/'C2145_C2152/D2146/BaseComplete.lean').read_text()
for f in ['GateObject.lean','Integration.lean']:
 s=(p.parents[2]/'C2145_C2152/Z2147'/f).read_text().splitlines()
 b+='\n'+'\n'.join(l for l in s if not l.startswith('import '))
Path('/tmp/Z2155-base.lean').write_text(b)
print('exact original historical D2146 and Z2147 source derivations')
