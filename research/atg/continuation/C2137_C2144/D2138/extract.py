from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2129_C2136/D2130/extract.py'))
b=Path('/tmp/D2130-Object.lean').read_text()
b=b[:b.index('namespace D2130Controls')]
c=p.with_name('Controls.lean')
Path('/tmp/D2138-Object.lean').write_text(b+'\n'+p.with_name('GlobalSound.lean').read_text()+'\n'+(c.read_text() if c.exists() else ''))
print('D2138 exact historical concatenation complete')
