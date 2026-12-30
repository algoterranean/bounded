from pathlib import Path
import runpy
here=Path(__file__).resolve().parent
runpy.run_path(str(here.parents[1]/'C2121_C2128/R2121/extract.py'))
old=Path('/tmp/R2121-adapter.lean').read_text()
Path('/tmp/R2137.lean').write_text(old+(here/'Search.lean').read_text())
