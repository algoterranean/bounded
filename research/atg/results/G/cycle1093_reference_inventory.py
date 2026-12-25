from pathlib import Path
import json,re,hashlib
root=Path('/workspace/scratch/b5b7365c2bdb/research/atg');src=root/'formalization';tex=(root/'manuscripts/PAPER_IV_Tensor_Geometry_Rev1093.tex').read_text()
audit=src/'SIXTYSEVENTH_PASS_AUDIT.txt'; exact={m[3]:(m[1],int(m[2])) for m in re.finditer(r'^([0-9a-f]{64})\s+(\d+)\s+(\S+\.lean)$',audit.read_text(),re.M)}
refs=sorted(set(r.replace(r'\_','_') for r in re.findall(r'\\(?:path|texttt)\{([^{}]+)\}',tex)))
modules=sorted(set(r.split('.')[0] for r in refs if (src/(r.split('.')[0]+'.lean')).exists()))
nonmod=[r for r in refs if r.split('.')[0] not in modules]
supp={
'PaperIVLocal1078Matched':['all_matched_rows'],
'PaperIVLocal1078Extension':['matched_in_quadratic_quotient'],
'PaperIVLocal1079Model':['GeoSentence_TV0_independent','GeoSentence_V0_independent'],
'PaperIVLocal1079FieldSentence':['FieldSentence_TV0_independent','FieldSentence_V0_independent'],
'PaperIVLocalBinary1080':['GeoBinary_PV1_independent','FieldBinary_PV1_independent','GeoBinary_true_universal_independent','FieldBinary_true_universal_independent'],
'PaperIVLocalContrast1081':['same_cut_input_separation','same_cut_sentence_separation'],
'PaperIVLocalBinaryContrast1081':['symbolic_to_flat_rich_nonproof','symbolic_to_flat_extended_nonproof'],
'PaperIVLocalNamedBridge1082':['named_to_flat_rich_nonproof'],
'RankOneModIndependence':['opposite_prime_rankonly_independence'],
'PaperIVSeries1081Independence':['literal_independence_V0'],
'PaperIVSeries1084BinaryIndependence':['binary_stationary_independence_V0'],
}
declarations=[]
for r in refs:
  if '.' not in r:continue
  mod,decl=r.split('.',1)
  if mod not in modules:continue
  declarations.append((mod,decl,'explicit'))
explicit_count=len(declarations)
for m,ds in supp.items():
  if m not in modules:modules.append(m)
  for d in ds:
    if not any(z[0]==m and z[1]==d for z in declarations):declarations.append((m,d,'supplemental'))
for m in modules:
 assert m+'.lean' in exact,m
 assert hashlib.sha256((src/(m+'.lean')).read_bytes()).hexdigest()==exact[m+'.lean'][0],m
names=[]
for mod,decl,kind in declarations:
 txt=(src/(mod+'.lean')).read_text()
 ns=re.findall(r'^namespace\s+(\S+)',txt,re.M)[0]
 assert re.search(r'^\s*(?:theorem|lemma|def|abbrev|structure|inductive|noncomputable def|private theorem)\s+'+re.escape(decl.split('.')[-1])+r'\b',txt,re.M),(mod,decl)
 names.append((mod,ns+'.'+decl,kind))
print('explicit module refs',len(set(r.split('.')[0] for r in refs if (src/(r.split('.')[0]+'.lean')).exists())),'explicit decl refs',explicit_count,'all imported',len(modules),'all decl probes',len(names),'nonmodule tokens',nonmod)
Path('/tmp/C1093PaperIVReferences.lean').write_text(''.join('import '+m+'\n' for m in sorted(modules))+'\n'+''.join('#check '+n+'\n#print axioms '+n+'\n' for m,n,k in names))
Path('/tmp/review1093-refs.json').write_text(json.dumps({'modules':modules,'declarations':names,'explicit_count':explicit_count,'nonmodule':nonmod},indent=2))
