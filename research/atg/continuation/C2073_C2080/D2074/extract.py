from pathlib import Path
import runpy
p=Path(__file__).resolve();runpy.run_path(str(p.parents[2]/'C2065_C2072/D2066/extract.py'))
b=Path('/tmp/D2066-Object.lean').read_text();b=b[:b.index('namespace D2066Controls')]
a=p.with_name('AllIndex.lean').read_text();a=a[a.index('namespace D2074'):]
Path('/tmp/D2074-Object.lean').write_text(b+'\n'+a)
print('historical nonempty Ax plus D2066 actual checker object derivations and all-index PIND')
with Path('/tmp/D2074-Object.lean').open('a') as fh:fh.write('\n'+p.with_name('Controls.lean').read_text())
