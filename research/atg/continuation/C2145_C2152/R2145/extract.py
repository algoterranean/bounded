from pathlib import Path
import runpy
here=Path(__file__).resolve().parent
runpy.run_path(str(here.parents[1]/'C2137_C2144/R2137/extract.py'))
old=Path('/tmp/R2137.lean').read_text()
Path('/tmp/R2145.lean').write_text(old+(here/'Transport.lean').read_text())
