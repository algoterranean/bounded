from pathlib import Path
import re,hashlib,sys
p=Path('research/atg/formalization');dest=Path('/tmp/audit1073')
prior=(p/'FORTYSEVENTH_PASS_AUDIT.txt').read_text().rsplit('=== Final source hashes',1)[-1]
old={n:(h,int(c)) for h,c,n in re.findall(r'^([0-9a-f]{64})\s+(\d+)\s+(\S+\.lean)$',prior,re.M)}
status={}
for l in (dest/'replay.status').read_text().splitlines():
 z=l.split()
 if len(z)==3:status[z[0]+'.lean']=(z[1],z[2])
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
files={f.name:f for f in p.glob('*.lean')}
new={n:f for n,f in files.items() if n not in old}
def good(n,f):
 l=dest/(f.stem+'.log')
 return status.get(n)==('EXIT=0',sha(f)) and l.exists() and (dest/(f.stem+'.olean')).exists() and not any(x in l.read_text(errors='replace') for x in ['error:','sorryAx',"declaration uses 'sorry'"])
bad={n:'independent exact replay not completed' for n,f in new.items() if not good(n,f)}
def deps(f):return {n+'.lean' for l in f.read_text().splitlines() if (m:=re.match(r'^\s*import\s+([\w.]+(?:\s+[\w.]+)*)\s*(?:--.*)?$',l)) for n in m.group(1).split()}
while True:
 more={n:'depends on pending '+','.join(sorted(deps(f)&bad.keys())) for n,f in new.items() if n not in bad and deps(f)&bad.keys()}
 if not more:break
 bad.update(more)
print('PENDING',len(bad),bad)
if '--seal' in sys.argv:
 reports=[]
 for n,reason in bad.items():
  f=new[n];h=sha(f);q=f.with_name(f.name+'.draft')
  if q.exists() and q.read_bytes()!=f.read_bytes():q=f.with_name(f.name+'.1073.draft')
  f.rename(q);reports.append(f'{h} {q.name}: {reason}');del files[n];del new[n]
 (p/'PENDING_INDEPENDENT_1073.txt').write_text('\n'.join(reports)+'\n');bad={}
if '--final' not in sys.argv:sys.exit()
assert not bad
rows=[]
for n,f in sorted(files.items()):
 h=sha(f);c=len(re.findall(r'^\s*(?:@\[[^\]]+\]\s*)?(?:private )?theorem\s+',f.read_text(),re.M));rows.append((h,c,n))
changed=[n for h,c,n in rows if n in old and old[n]!=(h,c)];missing=sorted(set(old)-files.keys())
assert not changed and not missing,(changed,missing)
with (p/'FORTYEIGHTH_PASS_AUDIT.txt').open('w') as out:
 print('Pinned Lean 4.26.0, official Mathlib v4.26.0. Independent Cycle1073 exact-new-source replay. Original dependency rehydration excluded from new declarations.',file=out)
 print('Prior',len(old),'modules',sum(c for h,c in old.values()),'declarations; changed',changed,'missing',missing,file=out)
 print('Current',len(rows),'modules',sum(c for h,c,n in rows),'named theorem declarations;',len(new),'new modules',sum(c for h,c,n in rows if n in new),'new declarations.',file=out)
 for h,c,n in rows:
  if n not in new:continue
  print('\n',n,h,c,'PASS independent',file=out)
  lines=(dest/(files[n].stem+'.log')).read_text().splitlines()
  for i,line in enumerate(lines):
   if 'axioms:' in line or 'not depend on any axioms' in line:
    print(line,file=out)
    while 'axioms:' in line and not line.endswith(']') and i+1<len(lines):
     i+=1;line=lines[i];print(line,file=out)
 print('\n=== Final source hashes (complete frozen fortyeighth-pass inventory) ===',file=out)
 for h,c,n in rows:print(f'{h} {c:3d} {n}',file=out)
ds={n:deps(f)&new.keys() for n,f in new.items()};done=set();order=[]
while len(done)<len(new):
 ready=sorted(n for n in new if n not in done and ds[n]<=done)
 assert ready,'dependency cycle'
 for n in ready:order.append(n);done.add(n)
s=(p/'verify_fortyseventhpass.sh').read_text().replace('fortyseventh-pass','fortyeighth-pass')
s=s.rsplit("echo 'PASS:",1)[0]+("for f in "+' '.join(order)+"; do\n  compile_mathlib \"$f\"\ndone\n" if order else '')+"echo 'PASS: all fortyeighth-pass source modules compiled. Inspect axiom audit and status for actual theorem scope.'\n"
q=p/'verify_fortyeighthpass.sh';q.write_text(s);q.chmod(0o755)
print('Current',len(rows),sum(c for h,c,n in rows),'new',len(new),sum(c for h,c,n in rows if n in new),'pending',bad,'changed',changed,'missing',missing)
