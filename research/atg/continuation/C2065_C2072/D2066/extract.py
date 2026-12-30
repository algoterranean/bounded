from pathlib import Path
import runpy
p=Path(__file__).resolve();runpy.run_path(str(p.parents[2]/'C2057_C2064/D2058/extract.py'))
b=Path('/tmp/D2058-Object.lean').read_text(); b=b[:b.index('namespace D2058Controls')]
a=p.with_name('GoalPIND.lean').read_text();a=a[a.index('namespace D2066'):]
Path('/tmp/D2066-Object.lean').write_text(b+'\n'+a)
print('D2058 fully derived object PIND and exact historical nonempty Ax')
with Path('/tmp/D2066-Object.lean').open('a') as fh:fh.write('\n'+p.with_name('Controls.lean').read_text())
