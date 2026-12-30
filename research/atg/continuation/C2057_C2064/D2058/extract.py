from pathlib import Path
import runpy
p=Path(__file__).resolve();runpy.run_path(str(p.parents[2]/'C2049_C2056/D2050/extract.py'))
b=Path('/tmp/D2050-Object.lean').read_text(); b=b[:b.index('namespace D2050Controls')]
a=p.with_name('PaidPIND.lean').read_text();a=a[a.index('namespace D2058'):]
Path('/tmp/D2058-Object.lean').write_text(b+'\n'+a)
print('D2050 actual Boolean object proof plus historical arithmetic/notation/PIND Ax')
with Path('/tmp/D2058-Object.lean').open('a') as fh:fh.write('\n'+p.with_name('Controls.lean').read_text())
