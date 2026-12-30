import re,sys
from pathlib import Path
allowed={"propext","Classical.choice","Quot.sound"}
count=free=0
for name in sys.argv[1:]:
    s=Path(name).read_text()
    if re.search(r"\berror:|\bSorryAx\b|\bsorryAx\b|uses .sorry.",s,re.I):
        raise SystemExit(f"Rejected error/axiom in {name}")
    a=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)",s,re.M)
    if not a: raise SystemExit(f"No printed audits in {name}")
    for theorem,ax in a:
        used=set(x.strip() for x in ax.split(",") if x.strip())
        if not used<=allowed: raise SystemExit((theorem,used-allowed))
        free+=not used
    count+=len(a); print(f"{name}: {len(a)} principal checks")
print(f"TOTAL: {count}; axiom-free: {free}; whitelist PASS")
