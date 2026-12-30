from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2137_C2144/D2138/extract.py'))
src=Path('/tmp/D2138-Object.lean').read_text()
# D2138 controls have a separate namespace; preserve actual theorem bodies.
mark='namespace D2138Controls'
if mark in src:src=src[:src.index(mark)]
else:
 print('check controls marker')
Path('/tmp/Z2147-base.lean').write_text(src)
print('exact historical source/printed derivations through D2138')
