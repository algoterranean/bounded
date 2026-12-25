"""Regenerate delivery manifest and zip outside the work folder."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZIP_DEFLATED
root = Path(__file__).resolve().parent
files = sorted(p for p in root.rglob('*') if p.is_file()
               and p.relative_to(root).parts[0] in {'baseline','experiments','results','output','proofs'}
               and '__pycache__' not in p.parts and not p.name.startswith('.'))
files += sorted(p for p in root.iterdir() if p.is_file() and p.name != 'SHA256SUMS.txt'
                and (p.suffix in ['.md','.tex','.csv','.py','.sh'] or p.name=='lean-toolchain'))
manifest = root/'SHA256SUMS.txt'
manifest.write_text(''.join(sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(root).as_posix()+'\n' for p in files))
path=root.parent/'ATG_Continuation_2026-12-23_v28.zip'
with ZipFile(path,'w',compression=ZIP_DEFLATED,compresslevel=9) as z:
    for f in files + [manifest]:
        z.write(f,'atg/'+f.relative_to(root).as_posix())
with ZipFile(path) as z:
    assert z.testzip() is None
    print(path,len(z.namelist()),'members')
print(sha256(path.read_bytes()).hexdigest())

