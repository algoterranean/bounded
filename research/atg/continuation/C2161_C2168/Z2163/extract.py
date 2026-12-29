from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2153_C2160/Z2155/extract.py'))
b=Path('/tmp/Z2155-base.lean').read_text()+'\n'
b+=(p.parents[2]/'C2153_C2160/D2154/CapObject.lean').read_text()
Path('/tmp/Z2163-base.lean').write_text(b)
print('exact historical D2154 and Z2155 prerequisites')
