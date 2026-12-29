from pathlib import Path
import runpy
here=Path(__file__).resolve().parent
runpy.run_path(str(here.parents[1]/'C2153_C2160/D2154/extract.py'))
old=Path('/tmp/D2154-Object.lean').read_text()
Path('/tmp/ROOT2167-object.lean').write_text(old+'\n'+(here/'Idempotent.lean').read_text())
