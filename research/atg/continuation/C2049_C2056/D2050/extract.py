from pathlib import Path
import runpy
p=Path(__file__).resolve();runpy.run_path(str(p.parents[2]/'C2041_C2048/D2042/extract.py'))
b=Path('/tmp/D2042-Object.lean').read_text(); b=b[:b.index('namespace D2042Export')]
a=p.with_name('BooleanObject.lean').read_text();a=a[a.index('namespace D2050'):]
Path('/tmp/D2050-Object.lean').write_text(b+'\n'+a)
print('actual historical nonempty Ax + D2042 object proof bodies combined')
with Path('/tmp/D2050-Object.lean').open('a') as fh:fh.write('\n'+p.with_name('Controls.lean').read_text())
