"""Run from any directory. No network or third-party Python modules needed."""
import csv, hashlib, json, pathlib, subprocess, sys, zipfile
root=pathlib.Path(__file__).resolve().parent
base=root/'baseline'/'Track_A'
if sys.version_info < (3,10) or not __debug__: raise RuntimeError("Use Python 3.10+ without -O")
def run(folder, script):
    return subprocess.check_output([sys.executable,'-B',script],cwd=folder,text=True)
def read(path):
    return json.loads(path.read_text())
def check(folder,script,path):
    actual=json.loads(run(folder,script))
    assert actual==read(folder/path), script
    print("PASS",folder.relative_to(root),script,path)
    return actual
archive=next((root/'baseline').glob('*.zip'))
digest=hashlib.sha256(archive.read_bytes()).hexdigest()
assert digest=='b6232c881b231349316cf76a23eea9270eb9b3f4b9baa6f0d9dabd66f4528e7f'
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None and len(z.namelist())==9
    for f in z.namelist():
        assert z.read(f)==(root/'baseline'/f).read_bytes()
for row in (base/'SHA256SUMS.txt').read_text().splitlines():
    sha,name=row.split()
    assert hashlib.sha256((base/name).read_bytes()).hexdigest()==sha
print("PASS 9 original members and 8 manifest entries",digest)
actual=check(base,'checks.py','expected.json')
assert actual==read(root/'experiments/actual.json')
for f in (root/'results').glob('*/*.json'):
    if f.stem in ['actual','supplied']: assert read(f)==actual
for role,script,ref in [('G','enumerate_geometry','collisions'),('E','packets','controls'),('R','predictor_checks','controls'),('A','batches','raw'),('D','replay','trace'),('X','audit','observations'),('X','fourier','fourier')]:
    d=root/'results'/role
    if script=='audit': print(run(d,'replica.py').strip())
    check(d,script+'.py',ref+'.json')
check(root/'experiments','audit.py','pi.json')
for role in ('A','R'):
    check(root/'results'/role,'cycle5.py','cycle5.json')
for role,script in [('X','cycle6'),('X','cycle7'),('X','cycle9'),('E','cycle5')]:
    d=root/'results'/role
    observed=run(d,script+'.py').strip()
    assert observed == (d/(script+'.txt')).read_text().strip(),script
    print('PASS',role,script,observed)
check(root/'experiments','batch.py','batch.json')
tiles=check(root/'experiments','tiles.py','tiles.json')
other=check(root/'experiments','tiles_review.py','tiles_review.json')
assert tiles['tiles']==other['tiles'] and tiles['cases']==other['alternate_layouts']==141
for script in ('blind','locality','retrieval','lists','rank','dialogue'):
    check(root/'experiments',script+'.py',script+'.json')
check(root/'results'/'R','cycle12.py','cycle12.json')
for folder,script in [(root/'results'/'E','cycle12'),(root/'experiments','geometry4')]:
    data=run(folder,script+'.py').strip().splitlines()
    expected=(folder/(script+'.txt')).read_text().strip().splitlines()
    # Printed decimal approximations supplement the exact Fraction checks.
    if script=='geometry4':
        assert data[-2].split()[0]==expected[-2].split()[0]=='837439977499033/1227006147213000'
        assert [r for r in data if '.' not in r]==[r for r in expected if '.' not in r]
    else:
        assert data==expected
    print('PASS',folder.relative_to(root),script,data[-1])
check(root/'experiments','trace28.py','trace28.json')
for role,expected in [
        ('G','G28 finite controls 32768 1000 381'),
        ('A','A28 finite controls 125000 8192 10000'),
        ('Z','Z28 checked 511 counter inputs and 16689 monotone circuits')]:
    actual=run(root/'results'/role,'cycle28.py').strip()
    assert actual==expected, actual
    print('PASS',actual)
for path,expected in [
        ('experiments/selection207.py',"Coverage 50948 15088 30\nDescent 8192\nMoments 57\nD207 22880\n4095 level patterns\n15474\nE213 98241\nR214 6912\n1 ['101', '001', '010']\n2 ['010', '010', '101']\nX216 42 71\nL217 47904\n21504\nscores pass\n62720 checks\n100 boundaries"),
        ('experiments/rewind192.py',"Restored traces 26244\nOverrides and suppression 676664\nE192 468\nR193 OK\nD195 24576\nX196 8192\nL197 7116\nA198 OK\nZ199 16384\nX200 2048\nX201 4374\nA202 1024\nX204 256\nR205 OK\nX206 7293"),
        ('experiments/gates177.py',"PI159-truth-tables 65535 4023\nPI160-projection 65536\nPI162-reserve 102400\nE177 [1, 3, 6, 10, 15]\nR178 2564\nG179 4680\nD180 24334\nA181 26244\nX182 8322\nL183 1953 43\nZ184 4096\nR185 262144\nX186 120028\nG187 19302\nE188 7290\nD189 45\nA190 88209\nL191 4164"),
        ('experiments/frontier163.py',"PI154 97865\nR171-digits 18675\nPI155-private 4165\nPI156-flats 376\nPI157-masks 4890\nPI158 16384\nR163 12884\nD164 8533\n1024 523776\nE166 19764\nA167 20099\nX168 418 940\nL169 574\nZ170 96768\nR171 152526\nX172 7194\nG173 4\nE174 174592\nX175 216\nX176 14400"),
        ('experiments/intercept149.py',"PI150 32297\nPI151 554533 124\nPI152 3520\nPI153 166375\n11145\nX149 575\nR150 21844\nG151 25420\nTrue\n186258\nD153 1240\nL154 81\nX154 62748\nZ155 52\nL157 768\nE158 10240\nR158 16380\nX159 270\nA159 604725\nX160 43435\nG160 61104\nD161 41776\nE162 14950\nX162 69300"),
        ('results/E/cycle32.py','E32 checked 511 parity and counter words and 43 heap evaluations'),
        ('results/G/cycle32.py','G32 finite controls 584 248 256'),
        ('experiments/guards32.py','1996 timer lengths and 20480 guard tests'),
        ('experiments/masks32.py','150 552 262144'),
        ('experiments/repairs32.py','8214'),
        ('experiments/schedules32.py','Z34 native schedules 302'),
        ('experiments/boundary32.py','boundary and path controls 3458 162'),
        ('results/G/cycle36.py','G36 finite controls 1552 14 768 512'),
        ('results/R/cycle36.py','R36 central products and omitted inputs 1648 32904'),
        ('experiments/choice36.py','choice controls 84 336 34368 1364 4020'),
        ('experiments/anchors38.py','15676'),
        ('experiments/intervals38.py','R38 epoch counts 340'),
        ('experiments/phases39.py','phase checks 3244'),
        ('results/R/cycle40.py','R40 diagonal orders erasures 256 512 64'),
        ('results/D/cycle40.py','D40 layer and list checks 256 104976'),
        ('experiments/funded138.py',"PI146-148 34150 1404 19683\nPI149 32\nE138 19708\nG138 147456\nX138 38637\nA139 6561 2280\nR139 4096\nD140 6688\nL141 16384\nZ141 5320 1024\nX142 31023\nE143 2048\nD143 8262\nX145 21870\nR145 15\nG146 50978\nA147 26244\nX147 13158 329 311\nZ148 4367"),
        ('experiments/restore128.py',"PI141-143 10000 5670\nPI144-145 2835 4823\nG128 19683\nE128 32256\nX128 7155\nD129 20412\nA129 115150\nR129 171465\nL130 45\nZ130 448\nX131 9960\nG132 2016\nE132 90298\nX133 1416\nD133 43688\nA134 7447\nR134 24696\nX135 80385\nG136 816 846\nR137 178061"),
        ('experiments/recovery119.py',"PI135 75600 710 169\nPI136-140 5880 5684\nG119 8384\nE119 23328\nX119 3741\nA120 26244\nD120 4580\nR120 253125\nX121 2166\nG122 10795\nD122 4880\nE122 4080\nR123 501\nX123 510\nA124 4 8 16 32\nG124 1100\nX124 6800 3279\nG125 65259\nX125 8 2 34592\nX126 87360 127\nA127 258750\nX127 8736\nG127 checks passed"),
        ('experiments/traffic108.py',"PI125 114 972\nPI126 209952\nPI128 24035\nPI130 15376 999\nG108 26244\nA108 15309\nE109 65636\nX109 224\nR109 5000\nD110 1728\nA110 15688\nG111 324\nX111 1296\nD111 3076\nE112 157\nL112 32896\nR112 4191\nX113 128\nX114 89118\nX115 2048\nX116 97\nL117 121680\nZ117 1710\nPI133 14604"),
        ('experiments/batches99.py',"PI120 2464 16\nPI121-122 8192\nPI123 1540\nG99 6015\nA99 1710\nE100 51200\nX100 272\nD101 4608 144\nG102 OK\nX102 265\nR103 8100\nE104 256\nA105 13\nG106 250\nD107 4851\nA107 16384"),
        ('experiments/walk92.py',"PI116 32768\nPI117 10/3 1/4\nPI118 11264\nPI119 16024\nG92 81 48\nA92 3072\nL92 2048\nE93 343\nR93 4096\nX93 4 32\nD94 52488\nZ94 1080\nE95 4096 256\nX96 165\nL96 1060\nD97 8192\nG97 32768"),
        ('experiments/geometry85.py',"PI111 10 40\nPI112 256\nPI113 2 4 8 16\nPI115 3\nPI114 576\nG85 8 4 32\nA85 324\nX86 225\nE86 188 135549 72\nR86 256 11160 [2, 2, 3, 2, 3, 2, 2]\nD87 276\nZ87 1022\n2 2\n8 20\n32 170\n128 1410\nE88 32768\nX89 1024\nL89 8192\nA90 18769\n2 2\n8 20\n32 170\nD90 34208\nR90 7 255\nE91 64 2\nR91 32 66"),
        ('experiments/repair78.py',"stacks 1296\nwindow 168\nextension 380\nL78 64\nX78 256\nZ78 176\nD79 4096\nA79 3375\nR79 414 1494\nE80 414 571164\nE80c 256\nG80 6 21120\nX81 112\nZ81 196\nR82 414 9989\nG82 8192 496\nD83 539\nL83 420 9990\nA84 96"),
        ('experiments/clocks72.py','prefix 512\ndecision 34992\nX72 128 3\nD73 3304 22656\nA73 2444\nR73 14641 216\nG74 4923 6561\nE74 49152 3840\nX74 32400\nshared pair 12288\nX75 139 10240\nZ75 clocks 10500\nfloor 3680\nG76 9548\nZ77 8 10000\ntimeout 1296'),
        ('experiments/local69.py','36\n256 15309\nR67 12 140 10\nDFS 2055\n6884\nintersections 65536\nD69 676352\ntrue prefixes 576\nforced 44240\ncover 104960\nunary 5832'),
        ('experiments/advice65.py','27\nR62 filtered systems 3276\n98304\n131072\nbatch runs 9\nshrink 173239\nfirst change 16384'),
        ('experiments/ascent57.py','2 8\n3 128\n4 32768\n530\n2527\n512\ncover 50601 14935\ncosets 4374'),
        ('experiments/controls51.py','R51 cyclic 1024\n14112\n99923\n16384\n81499\n3072\n45955\n40320\n26502\n32000\ncorrection 46080'),
        ('experiments/transfer53.py','transfer 11 51 6144 offsets 42410'),
        ('experiments/native48.py','3724\n680 2401\n15624\n192'),
        ('results/R/cycle44.py','R44 polar and cube 512 256'),
        ('experiments/total44.py',"rollback 32768\n4096\n625\nX44 path counts 36\n4096\n36\n4094 words\nD46 quadratic maximum 14091\n147456"),
        ('experiments/circuits40.py','products 256 scatter 625\n4096 words checked\nR41 exact distance 62496')]:
    source=root/path
    actual=run(source.parent,source.name).strip()
    assert actual==expected, (path,actual)
    print('PASS',path,actual)
for _script, _expected in [('resumed231.py', 'Z227 255\nX230 16384\nL231 900\nG232: 1000 factored constraint systems\nD235 policy control 10496'), ('probes236.py','E236 3003'), ('policy237.py','A237: 3000 join-tree controls; 1000 arbitrary binary interaction controls')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop',_script,_actual.replace('\n','; '))
for _script, _expected in [('resumed239.py','L239 5050\nD241 profiles 256'), ('gates243.py','E243 33392\nE243 abstract (True, 55) (False, 127)'), ('policy245.py','A245: 1200 Horn learning systems; 28 fiber ranks; 16000 mixed-language assignments'), ('productive247.py','PI-171 finite prefix search 1200')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 2',_script,_actual.replace('\n','; '))
for _script,_expected in [('resumed248.py','L248 672'),('productive249.py','Z249 native decorated table/equality slice: 64 controls, identity rank 8'),('prefix252.py','D252 bounded output common misses: 52032'),('policy254.py','A254: 4200 raw Horn/learning tests; 7 all-output and shared-anchor cases'),('moments256.py','PI-172 cross-moment controls 508')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 3',_script,_actual.replace('\n','; '))
for _script,_expected in [('branch257.py','L257 finite context controls 4789'),('productive258.py','Z258 field branching: 54 legal words, 5 leaves, all 255 prefixes checked'),('union259.py','G259 union frontier 72 occurrence checks 45'),('sign260.py','D260 sign-box checks: 17700'),('pump262.py','E262 28320\nE262 late-native 54 57 5 6'),('affine265.py','PI-173 affine controls 2730 stronger instances 565')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 4',_script,_actual.replace('\n','; '))
for _script,_expected in [('relative266.py','L266 finite omission controls 10500'),('forget268.py','G268 forgetful-field controls 570'),('transfer269.py','D269 same-clock stroke transfers 5424\nD269 paired insertions 29400'),('transfer270.py','E270 two-way 77 83\nE270 compensated 45 48 48 45 1111 11111 11111 1111'),('class271.py','R271 1279 6130 37'),('symmetric272.py','A272: 54400 symmetric emission alternatives; 56 fresh-name sign cases'),('pump_sign274.py','PI-174 pump/sign controls 525'),('batch276.py','PI-176 exact template/tag controls 17280')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 5',_script,_actual.replace('\n','; '))
for _script,_expected in [('tag279.py','G279 checks passed: exact min-sum, distinct class OR, strict tuple progress, unary MaxCut, fixed-control clause compilation'),('causal280.py','D280 prefix sign profiles 3108\nD280 native late discrimination 7 84 92'),('shifts281.py','E281 streaming 45 45 1111 1111 42\nE281 return 77 83 111 111 0 bad demand/clip rejected'),('resource283.py','PI-177 resource controls 22688'),('crosscut284.py','A284: 16 field codewords; 120 pair distances; 1140 phase profiles/splice checks'),('width286.py','PI-178 causal width controls 1600')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 6',_script,_actual.replace('\n','; '))
for _script,_expected in [('native_tag289.py', 'G289 actual serialized native checks passed: 208 routed edge runs; conflict-cover threshold exact'), ('archive290.py', 'D290 native accepting runs, assignment verification, exact crossing record counts: 2032'), ('guards291.py', 'E291 guard splice 33 35 00 11 00 free guard 0 literal guard 3\nE291 latent guard propagation [0, 1, 1, 0]'), ('splice292.py', 'R292 950 341'), ('projection293.py', 'PI-179 projected splice controls 1200'), ('interface294.py', 'A294: 900 padded actual raw local-pair profiles; 8400 seed assignment checks; 900 exact cover intersections')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 7',_script,_actual.replace('\n','; '))
for _script,_expected in [('interface298.py', 'G298 checks passed: 100 support joins, 426 balanced grid cuts, induced matching and fooling sets'), ('interface299.py', 'R299 640 2342 7205'), ('guard300.py', 'D300 paired exact-width guard controls: 4752'), ('charts302.py', 'A302: 900 chart intersections/membership/clauses; 8000 mixed checks; 1500 sampled cover charts')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 8',_script,_actual.replace('\n','; '))
for _script,_expected in [('avoid305.py', 'L305 padding assignment checks 5220 batch maps 9600 width splits 9600'), ('mixed308.py', 'G308 finite checks passed: 320 quotient joins, basis-cover checks and grid measure inequalities'), ('monitor309.py', 'R309 1200 579 822 2070 672'), ('compress310.py', 'D310 dispatch/silent-event controls: 511'), ('short_degree307.py', 'E307 9410'), ('quotient312.py', 'A312: 360 invariant-subspace searches; 655 certified rank cuts')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 9',_script,_actual.replace('\n','; '))
for _script,_expected in [('zero315.py', 'Z315 prefix completions 1758 native products 800 live endpoints 3819'), ('factored317.py', 'G317 800 151 253 716 1022'), ('cylinder318.py', 'R318 4080 4000 1031'), ('cache319.py', 'D319 cache and output-batch controls: 756 1536'), ('chart321.py', 'A321 1100 64016 293 22038 188')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 10',_script,_actual.replace('\n','; '))
for _script,_expected in [('modular326.py', 'E326 modular digit checks 15841, low-rank/sparse normalization checks 48220'), ('window327.py', 'R327 1800 163894 520 1524'), ('trellis328.py', 'G328 500 500 1000 426 261 739 1022'), ('exceptional329.py', 'PI183 exceptional-gate controls: 1020 embed checks, 76800 transcript checks\nPI183 prefix rigidity controls: 1000')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 11',_script,_actual.replace('\n','; '))
for _script,_expected in [('tail333.py', 'E333 rotation counts 510, OR-form probabilities 33, exact potentials 1490, residue shifts 60000'), ('residual334.py', 'R334 truth guesses 17996, BFS rounds 1190, closed certificates 346, listed distinct words 844'), ('residual335.py', 'G335 1200 21542 3000'), ('sparse336.py', 'D336 short extension families 150, actual witnessed misses 1588')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 12',_script,_actual.replace('\n','; '))
for _script,_expected in [('crossings342.py', 'crossings342: 4681 honest reconstructions; 2789 cap rejections; 4732 corrupted boundary rejections; 8 full two-direction sweeps'), ('routing343.py', 'abstract routing word/table checks: 16320\nepsilon-NFA capped count threshold sanity checks: 256'), ('cover344.py', 'D344 mask checks 567, covered distinct tautology raws 32, unique cube sizes 2,4,8,16')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 13',_script,_actual.replace('\n','; '))
for _script,_expected in [('highname350.py', 'R350: 2000 random high-name controls passed; 1141 deliberate upper overcounts.'), ('portfolio351.py', 'passed 15000 exact OR replay steps; 37043 removed-state instances; 60000 overlapping eligibility cases\npassed 5000 threshold-chart clause/output-prefix comparisons'), ('frontier352.py', "{'patch': 747, 'held_patch': 627, 'late_patch': 453, 'held': 3373, 'tests': 5256, 'prior_success': 86}")]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 14',_script,_actual.replace('\n','; '))
for _script,_expected in [('acquire358.py', 'R358: 3000 acquisition controls (1700 sparse targets, 1300 refutations); 1000 rank controls passed.'), ('tensor359.py', 'passed 200 exhaustive gadget, polynomial tensor, common-zero and prefix-compatibility controls'), ('returns360.py', 'actual native runs 11430 crossings 29534 rank-pass tables 30 zig height 3'), ('information362.py', 'PI187 finite helper controls 1800 positive success 1789')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 15',_script,_actual.replace('\n','; '))
for _script,_expected in [('compress366.py', 'R366: 1222 exact projection/expansion checks, 790 overflow checks; terminal-wall success preservation passed.'), ('tensor367.py', 'passed 300 exact nonlinear chart/basis controls and explicit empty feature-preimage control'), ('context368.py', 'native traces 2520 crossing records 10028 monotone refinements 980 strict example rank 2'), ('poset370.py', 'PI188 guard implications 23400 marked count arrays 2046')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 16',_script,_actual.replace('\n','; '))
for _script,_expected in [('kernel374.py', 'R374: 1301 exact kernel equivalences, 1699 structural overflow controls, 90 unbounded-name-family samples and one-variable fallback passed.'), ('gate375.py', 'passed 400 dynamic gate-graph source/solution checks and provenance mutations'), ('trigger376.py', "{'runs': 5336, 'regular': 224, 'reject': 1344, 'repeat': 448, 'patched': 636, 'success_fallback': 4}"), ('balanced378.py', 'balanced native tables 9 variable fields 11232 marked prefix positions 3259602 independent pair bits 28')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 17',_script,_actual.replace('\n','; '))
for _script,_expected in [('branch382.py', 'R382: 3000 random cases; 2097 exact structural comparisons, 1488 failed-tree checks, 258 rejected missing-child certificates, 84 deliberate incomplete sparse-search cases.'), ('gate383.py', 'passed 400 dynamic gate-graph source/solution checks and provenance mutations\npassed 400 acquired growing-chart raw/compatible controls, 390 register controls and 1000 clock checks'), ('portfolio384.py', 'passed 400 dynamic gate-graph source/solution checks and provenance mutations\nconditioned kernel exact 724 kernel positive 514 overflow 776 local chart exact 497 local overflow 53'), ('sparse386.py', 'PI190 sparse sketch controls 1800 prefixes 303628 active deviations 15943')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 18',_script,_actual.replace('\n','; '))
assert run(root/'results'/'E','control381.py').strip()=='E381 controls passed: 512 F2 matrices, 200 integer swap instances, 3 exact fibers'
print('PASS resumed loop 18 control381.py')
for _script,_expected in [('barrier390.py', 'R390: 828 exact tag/witness checks; 348 dense-cube avoidance and common residual family checks.'), ('gate391.py', 'passed 600 scattered chart/actual raw controls, 2013 accepted certificate comparisons, sparse-name prefix case'), ('splice392.py', 'exact splice pairs 750 pairs with genuine same-side local returns 750 same-width CNF misses 3'), ('width394.py', 'PI192 exact NFA cases 300 distinct selected 419 exhaustion checks 216 pump checks 500 fixed bands 1600 short alignments 1600')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 19',_script,_actual.replace('\n','; '))
assert run(root/'results'/'E','control389.py').strip()=='E389 native control passed: 4 padding widths, all toy inputs/outputs and certificates'
print('PASS resumed loop 19 control389.py')
for _script,_expected in [('project398.py', 'R398: 500 synchronized traces (423 held halts, 486 lag/no-join), 275 exact native prefix conflicts passed.'), ('projection399.py', 'passed 40 exhaustive graph/helper projections, 10 full padded native raw/V controls, 200 gate valuation controls'), ('decision400.py', 'physical decision wrappers 135 projected original checkpoints 44715 verified YES 17')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 20',_script,_actual.replace('\n','; '))
for _script,_expected in [('complete406.py','R406: 140 output-aware live-cycle completions, 750 complete splice traces, 375 visited-block revisitation cases passed.'), ('monotone407.py','passed 256 pair gadget valuations, 50 projection cases, 5 full native raw/V cases and 100 rank/carry matrices'), ('flat408.py','rank slices 159 same-clock trace conversions 2040 checkpoint comparisons 73440'), ('floor410.py','PI194 no-scan native endpoint and length-floor checks 160')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 21',_script,_actual.replace('\n','; '))
assert run(root/'results'/'E','control405.py').strip()=='E405 controls passed: 2730 width-two repair paths, 126 actual native parity tables, 3240 free-layer routing cases'
print('PASS resumed loop 21 control405.py')
for _sub,_script,_expected in [('experiments', 'resolution412.py', 'resolution412 actual tables 16 canonical width3 steps 32722 phase-only width3 steps 28256'), ('results/E', 'control413.py', 'E413 controls passed: 4 actual native permutation tables; control-only unit contradiction without selecting endpoint'), ('experiments', 'repeat414.py', 'R414: 316 variable-copy complete trace controls, 300 nontrivial ordinal-orbit cases, 16 positive canonical-style wrong-answer/reject pumps passed.'), ('experiments', 'affine415.py', 'passed 456 affine one-hot sets, 384 affine branch identities, 580 actual native reset-window trace rows, swap and polynomial identity controls\npassed 200 joint affine/Segre-incidence rank cover controls'), ('experiments', 'allocation416.py', 'exact-width wall-reading allocations 21 unique forbidden correct-length slope case 1'), ('experiments', 'menu418.py', 'PI195 dense promise-gap selected paths 830 finite cardinality menus 620\nPI195 padded canonical inverse-vector 2442')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 22',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'menu420.py', 'L420 menu interpolation 540 dual columns 301 checked inverse evaluations 1375 duplicate-image controls 349 noninjective exception 1'), ('results/E', 'control421.py', 'E421 native compiler control passed: 16 exact runs; active runtime independent of trailing padding'), ('experiments', 'interval422.py', 'R422: 1082 exact virtual-tag trials, 2 virtual right-wall scans, first-invalid/later-verifying trial and 1000 threshold checks passed.'), ('experiments', 'incidence423.py', 'passed 25 actual same-width translated misses; Segre tuple rank 25, affine chart bound 7; 32025 reconstructed/real native row comparisons'), ('experiments', 'compress424.py', 'annotated-deletion successes 224 exact virtual suffix trials 1080 short-menu comparisons 45'), ('experiments', 'sample426.py', 'PI196 exact finite field character controls 431 affine predictor checks 862 exact sample lengths 50')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 23',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'guard428.py', 'L428 native payload roundtrips 340 identical immediate-reject runs 2040 guard branch controls 1700'), ('experiments', 'hybrid430.py', 'R430: 81 distinct canonical tagged cases (18 actual long successes have short menu members), 1751 actual positive short-witness rank steps (181 rank exits), 1000 interval checks.'), ('experiments', 'incidence431.py', 'passed 27 actual canonical-width misses; common-row rank 27, affine cover bound 4; 28485 reconstructed/real rows; determinant -24\nactual factor label counts [3, 9, 27]; combined G415 affine lower bound 14'), ('experiments', 'cartesian431.py', 'passed 125 true Cartesian native tuples, marginals [5, 5, 5], Segre rank 125, chart bound 16; 194625 actual matched replay rows'), ('experiments', 'levels432.py', 'marker entry profiles 378 unbounded-name examples 6 annotated deletions 6 cut-range comparisons 6027'), ('experiments', 'trap434.py', 'PI197 actual native trap branch gate controls 96')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 24',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'universal436.py', 'L436 scale boundary checks 62 fixed-clock inequality checks 262 actual padded marked valid code cases 99'), ('experiments', 'chart438.py', 'R438: 181 actual accepted-output hull checks (239 extracted points), 5 verified original canonical rank steps, common-decoder and marker arithmetic passed.'), ('experiments', 'incidence439.py', 'passed 4 actual basis pin rows, 7 full prior-affine checks, native degree-one jet rank 4; 108 actual canonical words, common tuple rank 27, joint tensor rank 108, 135756 reconstructed/real rows; rho=1 multiplicity bound 14\npassed 200 additional overlapping actual-matrix-shaped triangular block rank controls'), ('experiments', 'marker440.py', 'actual boundary-entry composition comparisons 38880 greedy and exact marker construction passed; non-fence marker passed'), ('experiments', 'degree442.py', 'PI198 actual affine CNF truth functions 420 span upper certificates 420 random derivative escapes 191 constructed true high-degree escapes 18')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 25',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'steps444.py', 'L444 exact balanced prefix path cases 65 actual expanded extension-value checks 176'), ('results/E', 'control445.py', 'E445 controls passed: 320 finite elimination proofs/queries, 616 actual reversed-layout native runs'), ('experiments', 'frontier446.py', 'R446: 500 random event families, 60 actual native backward traces (56 nonmonotone output-site orders), 1556 exact narrow/wide comparisons, unsafe-retirement and wrong-output hull controls passed.'), ('experiments', 'deriv447.py', 'passed 4 actual in-span epoch rows, derivative rank 4, 4 actual order-2 selected cubes; 108 actual canonical misses, physical tuple rank 27, derivative/history rank 108, 137700 actual replay row comparisons'), ('experiments', 'suffix448.py', "exact clock/trace comparisons 576 actual expanded rows 593546 macro cases {'return': 40, 'accept': 36, 'reject': 36, 'loop': 32, 'macro_truncated': 48, 'event_loop': 38}"), ('experiments', 'simulation450.py', 'PI199 finite checker equivalence 64 toy tagged validation cases 16')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 26',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'skeleton452.py', 'PI200 short-line skeleton controls 6 enumerated rule-reference skeletons 902 occurs check passed'), ('results/E', 'control453.py', 'E453 controls passed: 75 cover-vs-active-set minima and 60 unique tagged OR nodes'), ('experiments', 'exception454.py', 'R454: 400 exhaustive small-subspace comparisons, 1180 branch nodes, 17 small-hull successes without any full-width cover, 400 seeded unique-append tests; actual repeated-bit native source frontier 6→0.'), ('experiments', 'moments455.py', 'passed 300 linear updates, 300 finite cyclic graph span controls, 9 actual reverse-append native source words/72 genuine events, degree1/2/3 ranks [9, 9, 9], actual moment-relation verifier escape\npassed exact 256-candidate source membership scan (nine outputs), four actual independent relative moment-nullity escapes'), ('experiments', 'append456.py', "exact source trace comparisons 648 expanded rows 397746 overflowed native runs 90 genuine valid macro outputs 63 macro cases {'return': 36, 'accept': 72, 'reject': 36, 'loop': 36, 'truncated': 72, 'event_loop': 36}"), ('experiments', 'schema458.py', 'PI200 exact independent/shared core checks 8 schematic image abstraction checks 12')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 27',_script,_actual.replace('\n','; '))
assert run(root/'experiments','rigid452.py').strip()=='PI200 EF rigid controls 8: valid extension, final/earlier/RHS freshness, distinct atoms, occurs, repeated match'
print('PASS resumed loop 27 rigid452.py')
for _script,_expected in [('base462.py', 'R462: 12 actual compressed wall-reading traces (20 spatial-cap, 4 retreat-window, 24 high-high classifications), 400 exhaustive pin comparisons, 1405 search nodes passed.'), ('tapecap463.py', "passed actual blank far-head rank0, write rank escape5, blank bounce crossing escape, simultaneous/terminal-write priority; 76 genuine prefix row comparisons\npassed 150 random serialized finite-source cap controls, 3704 actual prefix row comparisons; cases {('closed', False): 128, ('rank', False): 18, ('closed', True): 4}\npassed time-indexed chart contrast: sequential writer global rank escape, layered rank0 on 18 elapsed layers; genuine same-row independent pair at t=7; 615 prefix row comparisons"), ('delta464.py', 'actual successful high-work entries 5 delta/traffic escapes 2 adequate scripts 3 affine entry dimension 4 base mismatch checks 416'), ('moment_search466.py', 'PI201 exhaustive actual-event-shaped moment exception cases 500 branch nodes 1128 successes 290 successes without full-width cover 183')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 28',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('results/E', 'control469.py', 'E469 control passed: 78732 budget rectangle inclusions; diagonal shrink counterexample'), ('experiments', 'prefix470.py', 'R470: 24 actual dual-guard tagged traces, 7176 authentic prefix rows, 48 suffix-entry checks, 24 actual completion cubes; rank-zero far-head atlas and same-row rank escape at t=7 passed.'), ('experiments', 'causal471.py', 'passed 4 actual causal rows with affine rank obstruction, 4340 actual quotient/native row comparisons, real profile maxima 363/724 vs quotient 1/2, 8 real suffix portal visits, actual clock-timeout loop 289 rows'), ('experiments', 'layer472.py', 'exact rows 6171 compressed events 249 time-layer singleton atlas records [(41, 41, 1), (81, 81, 1)]'), ('experiments', 'joint474.py', 'PI202 joint conflict/moment finite controls 400 nodes 3322 successes 237 strict joint random successes 15 explicit joint-only example passed')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 29',_script,_actual.replace('\n','; '))
for _script,_expected in [('residual478.py', 'R478: 16 authentic dual-stop source cases; 48 wrong-output work conflicts eliminated by pin, complete cache exact; 300 exhaustive two-kind pin corpora / 1587 nodes passed.'), ('quotient479.py', 'passed greedy actual writer quotient1 (32 descriptors), functional/source search 5/5 nodes; true toggle C=1 negative tree 3 nodes/1 actual BAD leaves, C=2 success 9 nodes; correlated raw candidate source-equivalent but functional class conflict, actual mismatch on enlarged source\nchecked extracted 1-word genuine finite antichecker against all 531441 literal one-state transducer tables\nactual greedy non-minimality: 35 genuine descriptors, locally maximal 5 classes (80 failed merge trials), complete functional search finds 2 classes in 9 nodes'), ('learn480.py', 'delay row states 8 event class 1 actual finite learner rounds 3 unit obstruction rounds 2'), ('padded482.py', 'PI203 padded clocks 100800 nested-budget comparisons 5389 passing menus 3290 short code-inclusion repairs 800 finite maximum checks')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 30',_script,_actual.replace('\n','; '))
for _script,_expected in [('orbit484.py', 'L484 orbit finite controls 270 exhaustive labeled comparisons, 90 full partition coefficient comparisons, 8 separator join counts'), ('lower486.py', 'R486: 72 actual native replays from rank sample inputs incl. 64 incoherent samples; 8 exact sandwiches; 280 exhaustive quotient-pair corpora, 1691 nodes, 4835 probes, 628 genuine lower acquisitions, 42 true-rank escapes.'), ('partition487.py', 'passed 100 exact synthetic partition contractions (ordinary/closed/brute), genuine PV-term fragment quotient spectrum [0, 0, 4, 5, 1, 0, 0, 0, 0]; weak forced-private merge, local-collapse/rel conflicts and optional-match counts 1/4/2'), ('persistent488.py', "delay row states 8 event class 1 actual finite learner rounds 3 unit obstruction rounds 2\npersistent C=1 ('record obstruction', 2, 2, 8) persistent C=2 ('covered', 4, 4, 395) actual traffic events 101 max-coordinate multiplicity 7 average cap 267"), ('orbit490.py', 'PI204 orbit stage controls 240 SAT 45 local impossible reason/literal checks 18183 partition extensions 1155')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 31',_script,_actual.replace('\n','; '))
for _script,_expected in [('sort492.py', 'L492 sort controls 1426 exhaustive records, 600 randomized records, 500 ordered-gluing pairs'), ('degree494.py', 'R494: 1200 exact clause-event monitors, 125 exhaustive three-resource corpora / 249 nodes, 59 safe functional certificates, 11 genuine degree obstructions.'), ('interface495.py', 'passed 225 actual-term fragment private-pattern joins: rank15, genuine length equations rank1; 4624 shared-label/Boolean-bit joins rank68; actual nested interface rank2 vs first-level rank1 with two forced secondary conflicts\npassed non-sink actual partial-interface identity minor rank2, full weak-compatibility rank4'), ('rectangle496.py', 'actual successful words 16 joint incidence rank 4 actual source transcripts 4 partial samples 10 splice conflicts 6 duration rank mod2 1'), ('canonical498.py', 'PI205 canonical quotient controls 120 positive 110 labeled checks 364848 total quotient models 1931 numeric-order caveat passed')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 32',_script,_actual.replace('\n','; '))
for _script,_expected in [('minor500.py', 'L500 cube-minor controls 14 exact high-level/mux graphs to 128 wires, 36408 canonical stage visits; all branch and layer-bag checks passed'), ('product502.py', 'actual successful words 16 joint incidence rank 4 actual source transcripts 4 partial samples 10 splice conflicts 6 duration rank mod2 1\nR502: 32 real cross-word native histories (16 cut-product); direct product moment ranks 3 degree1 and 4 degree2; real conjunction degree1 obstruction; 240 exact rank/staircase/dual controls (73 nonrepresentable).'), ('interface503.py', 'passed 225 actual-term fragment private-pattern joins: rank15, genuine length equations rank1; 4624 shared-label/Boolean-bit joins rank68; actual nested interface rank2 vs first-level rank1 with two forced secondary conflicts\npassed non-sink actual partial-interface identity minor rank2, full weak-compatibility rank4\npassed 60 anchored graph spectra; 41239 genuine length-fragment weak joins with ranks 203→5→2→1; 225 constructor-tower joins with 60 private keys/base rank15; actual missing length-stratum counterexample\nverified common formal generated interface covers every actual recorded operation key in all 225 tower comparisons'), ('hole504.py', 'actual spoke histories 8 cross count 2 conflict edges 12 completion rank 4 hole-local palette lower 7 optional hole success time 611'), ('gap506.py', 'PI206 gap identities 900 exact DP palette comparisons 800 positive corpora 139 deterministic comparator root coefficients 1,2 passed')]:
    _actual=run(root/'experiments',_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 33',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'dict508.py', 'L508 dictionary controls 1350 exhaustive capacity/count cases, 500 random lists, 180 exact streamed decompositions and payload bicliques'), ('results/E', 'control509.py', 'lists=800 root_evaluations=5184 equal_product_pairs=639'), ('experiments', 'erasure510.py', 'actual successful words 16 joint incidence rank 4 actual source transcripts 4 partial samples 10 splice conflicts 6 duration rank mod2 1\nR510: 240 exact erasure/shortening/distance corpora (133 distance-stable); 12 genuine observed native cells rank3, 4 unknown holes, one prioritized positive real replay gives genuine degree-one obstruction.'), ('experiments', 'fingerprint511.py', 'passed 220 exact signed-imbalance matrix/count cuts, including 80 p+q>m cuts, 3086 feasible product-ratio checks\npalette 4, anchors 0, occurrences 4: literal rank 256, orbit rank 15\npalette 5, anchors 2, occurrences 3: literal rank 125, orbit rank 37\npalette 3, anchors 1, occurrences 4: literal rank 81, orbit rank 41\npalette 2, anchors 0, occurrences 4: literal rank 16, orbit rank 8\npassed 4 palette orbit/multiplicity controls and 60-occurrence tiered partition signature rank15 control'), ('experiments', 'split512.py', 'normalized same-cut trials 10 actual reconstructed rows 53950 compressed events 2746 seam exit moves 36'), ('experiments', 'fingerprint514.py', 'PI207 exact product controls 5421 multisets 300 record cases 123 passing congruence 2605 wrong-record/order rejections; too-small base counterexample')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 34',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'biclique516.py', 'L516 biclique controls 272 high-level/low-bit graph checks (to 16x16), 1593 exact products, 10469 parity/shift-add steps; branch and layer bags passed'), ('results/E', 'control517.py', 'arrays=1092 forward_difference_checks=14769 lists=800 fingerprint_equalities=639'), ('experiments', 'offset518.py', 'actual successful words 16 joint incidence rank 4 actual source transcripts 4 partial samples 10 splice conflicts 6 duration rank mod2 1\nnormalized same-cut trials 10 actual reconstructed rows 53950 compressed events 2746 seam exit moves 36\nR518: 4 real serialized D512 normalized variable-length native runs, 2 raw widths, common cut, no absolute coordinate side ownership; 200 exact offset/partial erasure tests.'), ('experiments', 'evaluation519.py', 'passed 57151 exact valuation/product equivalences, 100 partial evaluation matrix-rank cuts; size2 collision 9 vs10 and full augmented rank example\npassed CRT group isolation 28236 known valuation checks and 4588 injective multiset/evaluation-budget controls\npassed 770 exact coordinate-projected signed compatibility matrix/rank checks'), ('experiments', 'forced520.py', 'actual positive cube 16 actual cut signature groups 4 remote constraints passed; example budgets checked'), ('experiments', 'multipoint522.py', 'PI208 exact evaluation controls 40 palette/length/channel cases 20264 multiset checks 500 root-height checks 818 wrong-record rejections')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 35',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'prune524.py', 'L524 Horn controls 1441 exact implication comparisons, 300 full greedy/reverse checks, 1065 deletions; actual-term alias fragment 190 pair→15 star clauses'), ('results/E', 'control525.py', 'synthetic_eval_checks=6000 root_propagation_checks=2235 height_cases=300 lists=2720 equal_fingerprint_checks=2190'), ('experiments', 'rigidity526.py', 'actual positive cube 16 actual cut signature groups 4 remote constraints passed; example budgets checked\nR526: 32 real forced native histories, affine joint rank 11, quadratic joint rank 13, genuine original-name degree-two obstruction; 220 erasure rigidity controls (98 strictly larger).'), ('experiments', 'crossed527.py', 'crossed block identities and erasure bound=22824; sharp min examples=584; FD/equal ordinary ranks=1900; fields=2,3'), ('experiments', 'coded528.py', 'C=1,k=1: new independent bits 18, repeated names 54; old independent bits/names 64; physical trial k not K.\nC=2,k=8: new independent bits 24, repeated names 120; old independent bits/names 154; physical trial k not K.\nC=3,k=32: new independent bits 32, repeated names 224; old independent bits/names 256; physical trial k not K.\nC=6,k=10000: new independent bits 64, repeated names 832; old independent bits/names 602; physical trial k not K.\nC=20,k=1234: new independent bits 278, repeated names 11398; old independent bits/names 2574; physical trial k not K.\nactual native positive repeated-tag cube 16 actual transcript/phase groups 4 all cyclic phases checked'), ('experiments', 'forced_rank530.py', 'PI209 Boolean weight controls 15 degree/dimension cases 4505 coefficient tests; 500 punctures 175 full-rank erasure cases 500 arbitrary prefix lifts\nactual positive cube 16 actual cut signature groups 4 remote constraints passed; example budgets checked')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 36',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'seed532.py', 'L532 Horn-seed controls 150 exact CNFs (52 SAT), 165 seed nodes, 19200 direct-substitution/backdoor checks'), ('results/E', 'control533.py', 'fragment_checks=300 function_redundancy=300 relation_redundancy=300'), ('experiments', 'monorig534.py', 'actual positive cube 16 actual cut signature groups 4 remote constraints passed; example budgets checked\nR534: 128 actual ordinary monomial-gate native histories, degree2 prefix rank 57, degree3 prefix rank 60, 8 true original-witness fiber degree obstructions; 120 erasure controls (63 strict).'), ('experiments', 'library535.py', 'graph library enumeration=33867; pair minima h=1..6=[0, 0, 1, 2, 5, 9]; optimum degree-two omitted graphs=75; rank/erasure=150'), ('experiments', 'feature536.py', 'actual positive feature target layouts 16 exact width 2220 actual old rows 35648 unique forced auxiliary values, all prefix overlaps and invalid suffix comparisons checked'), ('experiments', 'feature538.py', 'PI210 feature graph controls 10668 AND-clause checks 210 library cases 4875 observed rows 33 full-rank erasure cases 823 arbitrary prefix projections; h8 d2 b2 rank163')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 37',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'activation540.py', 'L540 activation controls 7 polarity gate/triple cases, 220 exact projected CNFs (169 SAT), 3266 active-choice closure nodes'), ('results/E', 'control541.py', 'tag_checks=510 max_union=256 path_candidate_checks=1\nweighted_dags=250 enumerated_paths=1253'), ('experiments', 'shortfiber542.py', 'actual positive cube 16 actual cut signature groups 4 remote constraints passed; example budgets checked\nR542: 64 actual monomial-gate native histories; true minimal 3-unit and 3-actual-clause fixture escapes, rank57→58; 240 exhaustive filtrations (40 unit escapes, 31 clause escapes, 167 small-image automatic coverage).'), ('experiments', 'library543.py', 'graphs=66624 sufficient=7751 feasible=26801; cyclic sampled matchings=900; exact serialized cost checks=940'), ('experiments', 'ordinal544.py', 'actual positive feature target layouts 16 exact width 2220 actual old rows 35648 unique forced auxiliary values, all prefix overlaps and invalid suffix comparisons checked\nordinal atlas: 16 actual feature traces 35656 old rows 592 events 37 ordinal layers; shifted elapsed layers 20 first chart and traffic escapes verified'), ('experiments', 'leading546.py', 'PI211 leading support controls 300 cases 21568 columns 164 erasure-stable 72 coefficient-rank-strict cases; overlap example 57+4=61')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 38',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'support548.py', 'L548 support controls 280 stages caps passed [185, 254, 278, 280] complete choice checks 38828 triple obstruction 1'), ('results/E', 'control549.py', 'resolution_traces=510 frontier_dags=350 enumerated_paths=1283 max_frontier=8'), ('experiments', 'support550.py', 'actual positive cube 16 actual cut signature groups 4 remote constraints passed; example budgets checked\nR550: 240 exhaustive mask/anchor and dependency-preserving corpora (181 strict savings); 64 actual serialized monomial family histories, genuine fixture 4-clause pool separator vs 3-clause full-dependency support (126→102 bits).'), ('experiments', 'library551.py', 'packing layouts=11; top matching tests=1362; exact small union closure=5; native serialized width savings=21'), ('experiments', 'symbolic552.py', 'actual positive feature target layouts 16 exact width 2220 actual old rows 35648 unique forced auxiliary values, all prefix overlaps and invalid suffix comparisons checked\nsymbolic affine atlas: 16 actual feature histories 35648 old rows, max rank 3, 96 variable-write rows certified without point enumeration; outside/control/nonaffine dependence checked'), ('experiments', 'escape_spectrum554.py', 'PI212 weighted quotient controls 250 pattern cases 4435 charged queue nodes 4920 cost spectrum checks 737 independent escapes 1844 common dual witness rows')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 39',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'dominance556.py', 'L556 dominance controls 400 stages 102400 valuations 3687 deletions 2565 inactive-only 1281 collapses 886 common implications; constructor projection 2'), ('results/E', 'control557.py', 'boundary_cases=12775 weighted_cases=12775 threshold_cases=1125\nchoice_systems=350 unsat_systems=94 actual_row_descents=5768'), ('experiments', 'portfolio558.py', 'actual positive cube 16 actual cut signature groups 4 remote constraints passed; example budgets checked\nR558: 160 exhaustive partition/weighted-syndrome tests (29 multi-direction, 3 strict shared-library reductions); 64 real serialized native histories, genuine fixture full spectrum from 3 shared clauses vs 4 with full separator.'), ('experiments', 'choice559.py', 'ideal rank identities=898; arbitrary-mask unequal-intersection examples=806; exact forbidden-vector counts=300; exact rank reductions=600'), ('experiments', 'convergent560.py', 'convergent exact fibers: 4 actual positive native feature histories, common tail duration 242 nonaffine writes and distinct old states; B=2 certified, B=1 genuine key obstruction'), ('experiments', 'choice562.py', 'PI213 choice controls 3129 conditional avoidance comparisons 113 rational local-lemma certificates 184 deterministic union cases; compatible-overlap example passed')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 40',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'guard564.py', 'L564 guard controls 8890 ordinary actual constructor edges 8224 explicit inferred guard valuations; limits [2, 6, 254] each one base binary row'), ('results/E', 'control565.py', 'systems=180 unsat=66 actual_trace_paths=413 weighted_order_checks=250'), ('experiments', 'visibility566.py', 'actual positive cube 16 actual cut signature groups 4 remote constraints passed; example budgets checked\nR566: 180 exhaustive exact/quotient visibility corpora (75 quotient advantages), 100 exact multi-query cost cases; 4 genuine D560-style common-entry histories, convergent descriptor and real degree-defect intermediate key captured by 2 clause probes (45 bits).'), ('experiments', 'choice567.py', 'weighted exact contractions=400; factor monotonicity checks=4498; nontrivial shared cases=260; nontrivial cut cases=151; strict association cases=255; rank checks=800'), ('experiments', 'piece568.py', 'actual punctured tape flat: 8 positive width1200 native histories; common good duration 244 bad duration 245 ; rank3 needs 3 pieces, all genuine hole patterns checked; exact quotient merge rank52/delta2'), ('experiments', 'components570.py', 'PI214 conflict-component controls 500 full choice cases 271 SAT 239 multi-component 500 separator comparisons; shared-away example passed')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 41',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'occupancy572.py', 'L572 numeric occupancy controls 1200 finite fragments 223 realizable 418 recorded half links in realized assignments; parity-capacity obstruction passed'), ('results/E', 'control573.py', "fragments=350 diagnostics={'suffix': 184, 'length': 33, 'diseq': 4} satisfying_bounded_assignments=50251 relative_checks=1446764"), ('experiments', 'manybad574.py', 'actual punctured tape flat: 8 positive width1200 native histories; common good duration 244 bad duration 245 ; rank3 needs 3 pieces, all genuine hole patterns checked; exact quotient merge rank52/delta2\nactual positive cube 16 actual cut signature groups 4 remote constraints passed; example budgets checked\nR574: 160 finite many-bad ball/cover and degree-codim controls (36 nontrivial ball lower); 8 real common-key native successes, 4 good/4 bad need 2 pieces vs single-bad bound1, true profile degree2 and output degree1 verifier escape.'), ('experiments', 'affine575.py', 'triple sums/recovery=47244; sharp finite cover cases=76; exact saturated quotient cases=40'), ('experiments', 'paths576.py', 'actual punctured tape flat: 8 positive width1200 native histories; common good duration 244 bad duration 245 ; rank3 needs 3 pieces, all genuine hole patterns checked; exact quotient merge rank52/delta2\nentry-path atlas: 8 genuine width1200 histories rank53/codim3 leaves, disjoint exact coverage and missing acquisition; actual bad-line variant 2 bad/6 good same-key profiles, sharp two-piece quotient complement'), ('experiments', 'constructor578.py', 'PI215 constructor fragment controls 400 word/length cases 29 random SAT 160 bounded exhaustive comparisons; suffix/cycle/disequality obstructions passed')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 42',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'residues580.py', 'L580 dyadic elimination controls 2400 bounded numeric fragments 719 SAT 16896 actual difference edges; heterogeneous large modulus and residue cycle controls passed'), ('results/E', 'control581.py', 'explicit_list_cases=400 hall_failures=257 suffix_cases=756 fixed_lengths=12'), ('experiments', 'graph582.py', 'actual positive cube 16 actual cut signature groups 4 remote constraints passed; example budgets checked\nR582: 64 new serialized actual successful independent-unit histories, genuine common tail durations 247/248, 8 quadratic good profiles +56 incompatible triple-XOR bads ⇒4 safe pieces; actual consistency verifier degree4; 140 matching-degree/min grouped-cost checks.'), ('experiments', 'sparse583.py', 'sparse code layouts=63; unique outside-graph triple sums=140787; greedy extraction checks=60; exact cover controls=60'), ('experiments', 'legal584.py', 'actual punctured tape flat: 8 positive width1200 native histories; common good duration 244 bad duration 245 ; rank3 needs 3 pieces, all genuine hole patterns checked; exact quotient merge rank52/delta2\nentry-path atlas: 8 genuine width1200 histories rank53/codim3 leaves, disjoint exact coverage and missing acquisition; actual bad-line variant 2 bad/6 good same-key profiles, sharp two-piece quotient complement\nlegal gap completion: rank53/8 paths; rank54 one illegal field/3 legal fibers/12 local paths, exact legal cover despite binary deficit; actual singleton boundary witness matched genuine target 111'), ('experiments', 'fixed_roots586.py', 'PI216 fixed root controls 600 matching cases 202 SAT 398 Hall obstructions 5856 append comparisons 150 coloring reductions; symbolic huge length passed')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 43',_script,_actual.replace('\n','; '))
for _sub,_script,_expected in [('experiments', 'endpoint590.py', "actual positive cube 16 actual cut signature groups 4 remote constraints passed; example budgets checked\nR590: unchanged R582 table (224 live states), actual 64 successful source records verified; one-name positive miss F length15, Q=289, actual 24 rows, output '01', actual acceptance=True, W witness='0'. Overlong from row2 independent of future. No new source fixture."), ('experiments', 'trim594.py', 'PI217 exact local trimming controls 500 cases 475 SAT 250 forest messages 386 actual recolorings')]:
    _actual=run(root/_sub,_script).strip()
    assert _actual==_expected, (_script,_actual)
    print('PASS resumed loop 44',_script,_actual.replace('\n','; '))
for _script,_needle in [('test_provenance601.py','D600 formula syntax-only 9 conditional records'),('test_encoder597.py','synthetic valuation checks 64 prefix stability passed; 7 rejection tests passed'),('check_native598.py','exact literal substitutions and digests checked 22 all conditional'),('d600_native.py','D600 native reference: 2187 legal first-row cases'),('arithmetic602_reference.py','Actual standard reference satisfies 14 selected genuine arithmetic ground instances'),('diagnostic602.py','both first-append terms unequal to both 0 and 1')]:
    _actual=run(root/'experiments/ground_stage',_script).strip()
    assert _needle in _actual, (_script,_actual)
    print('PASS resumed loop 45',_script,_actual.replace('\n','; '))
for _stage,_manifest,_count in [('arithmetic597_stage','arithmetic596.json',7020),('combined597_stage','combined597_manifest.json',12371)]:
    _gd=root/'experiments/ground_stage'
    _actual=subprocess.check_output([sys.executable,'-B',str(_gd/'check602.py'),str(_gd/_stage),str(_gd/_manifest)],text=True)
    assert 'Independent decoded symbolic partial model:' in _actual and f'"clauses": {_count}' in _actual
    print('PASS resumed loop 45',_actual.strip())
    for _k in (1,2):
        _st=_gd/_stage
        _actual=subprocess.check_output([sys.executable,'-B',str(root/'experiments/macaulay599.py'),'verify','--manifest',str(_st/'stage.json'),'--dimacs',str(_st/'stage.cnf'),'--k',str(_k),'--certificate',str(_st/f'g599_k{_k}.json'),'--max-packed-bits',str(2**31)],text=True)
        print('PASS resumed loop 45 rank check',_stage,_k,_actual.strip())
for _script,_args,_needle in [('test_formation604.py',[],'13 invalid cases rejected'),('test_header604.py',[],'133468'),('bit605.py',['verify'],'independently replayed all literal RUP reasons'),('append605.py',[],'formed append range proof literal replay passed'),('check_stream606.py',[],'40 baseline actual native W/run cases plus 24 malformed pairs')]:
    _gd=root/'experiments/ground_stage'
    _actual=subprocess.check_output([sys.executable,'-B',str(_gd/_script),*_args],cwd=_gd,text=True)
    assert _needle in _actual, (_script,_actual)
    print('PASS resumed loop 46',_script,_actual.replace('\n','; ').strip())
for _stage,_manifest,_count in [('range610_stage','range610_manifest.json',34698),('reviewed610_stage','reviewed610_manifest.json',39956),('append610_stage','append610_manifest.json',113829)]:
    _gd=root/'experiments/ground_stage'
    _actual=subprocess.check_output([sys.executable,'-B',str(_gd/'check602.py'),str(_gd/_stage),str(_gd/_manifest)],text=True)
    assert 'Independent decoded symbolic partial model:' in _actual and f'"clauses": {_count}' in _actual
    print('PASS resumed loop 46',_actual.strip())
for _stage,_manifest in [('numeric618_stage','numeric618_manifest.json'),('reviewed_native618_stage','reviewed_native618_manifest.json')]:
    _gd=root/'experiments/ground_stage'
    _actual=subprocess.check_output([sys.executable,'-B',str(_gd/'check602.py'),str(_gd/_stage),str(_gd/_manifest)],text=True)
    assert 'Independent decoded symbolic partial model:' in _actual and '"clauses": 23458' in _actual
    print('PASS resumed loop 47',_actual.strip())
# Independent selected type attestation digest bindings, not machine-checking the mathematical proof.
import hashlib,json
_gd=root/'experiments/ground_stage';_rv=json.loads((_gd/'wshort617_equivalence_review.json').read_text())
def _cd(x):return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
assert _rv['formation_basis_sha256']==_cd(json.loads((_gd/'stream606_formation_basis.json').read_text()))
assert _rv['formation_library_sha256']==_cd(json.loads((_gd/'stream606_library.json').read_text()))
for _path,_h in _rv['proof_files_sha256'].items():assert hashlib.sha256((root/_path).read_bytes()).hexdigest()==_h
assert (_gd/'numeric618_stage/stage.cnf').read_bytes()==(_gd/'reviewed_native618_stage/stage.cnf').read_bytes()
print('PASS resumed loop 47 independent mathematical review artifact binding; no machine PV proof claim')
_actual=run(root/'experiments/ground_stage','powsat630.py').strip()
assert '15912' in _actual
print('PASS resumed loop 49',_actual.replace('\n','; '))
_actual=run(root/'experiments/ground_stage','towersat638.py').strip()
assert '7095' in _actual and '999' in _actual
print('PASS resumed loop 50',_actual.replace('\n','; '))
_actual=run(root/'experiments/ground_stage','acksat646.py').strip()
assert '21450' in _actual and '6500' in _actual and '23' in _actual
print('PASS resumed loop 51',_actual.replace('\n','; '))
_actual=run(root/'experiments/ground_stage','defmodel670.py').strip()
assert '119' in _actual and '155' in _actual and '5 composition-only' in _actual
print('PASS resumed loop 54',_actual)
_actual=run(root/'experiments/ground_stage','streammodel678.py').strip()
assert '2 composition descendants' in _actual and '20 checks' in _actual
print('PASS resumed loop 55',_actual)
_actual=run(root/'experiments/ground_stage','mirror686.py').strip()
assert '12 original' in _actual and '36 distinct' in _actual and '288 literal' in _actual and '36 open PIND' in _actual
print('PASS resumed loop 56',_actual)
_actual=run(root/'experiments/ground_stage','pind689.py').strip()
assert 'formed symbols: 129 schemas: 171' in _actual and 'paper theorem; not machine proof authenticated' in _actual
print('PASS resumed loop 56 formed transition witnesses, paper roots not machine-authenticated')
_gd=root/'experiments/ground_stage'
_actual=run(_gd,'local694.py').strip(); assert '1020' in _actual and '13 unit/conflict' in _actual; print('PASS resumed loop 57',_actual)
_actual=run(_gd,'pstar694_control.py').strip(); assert '65 reference' in _actual; print('PASS resumed loop 57',_actual)
_actual=run(_gd,'sharp697.py').strip(); assert '129' in _actual and '171' in _actual; print('PASS resumed loop 57 sharp formation controls (paper theorem roots)')
_actual=subprocess.check_output([sys.executable,'-B',str(root/'experiments/ground_stage/support703.py'),'verify'],text=True)
_obj=json.loads(_actual);assert _obj['full_stage_vars']==1061 and _obj['full_stage_clauses']==42776 and _obj['projection_models']==24 and _obj['conclusion_forced']==1020
print('PASS resumed loop 58 conditional selected support',_actual.strip())
_gd=root/'experiments/ground_stage'
_actual=run(_gd,'menu708.py').strip(); assert '41 live-state' in _actual and '8 exact' in _actual; print('PASS resumed loop 59',_actual)
_actual=run(_gd,'menu713.py').strip(); assert '140' in _actual and '243' in _actual and '65' in _actual; print('PASS resumed loop 59 formed menu barrier')
_actual=run(root/'experiments','unit721.py').strip(); assert '52' in _actual and '57' in _actual; print('PASS resumed loop 60 independent unit solver',_actual)
_actual=run(root/'experiments/ground_stage','support727.py').strip()
assert '1001220 old clauses × 72 rows' in _actual and 'survivors 1' in _actual
print('PASS resumed loop 61 full hybrid support check')
_actual=run(root/'experiments/ground_stage','amalgam749.py').strip()
assert '85' in _actual and '1001228' in _actual and 'mixed' in _actual.lower(), _actual
print('PASS Loop64 signed quotient gluing')
_actual=run(root/'experiments/ground_stage','compact750.py').strip()
assert '36081' in _actual and '87466' in _actual and '88546' in _actual and 'fa3011e2e65e4d6099fc49d7c3005704d9d7ef1a8e47f190af66d48757765e7a' in _actual, _actual
print('PASS Loop64 compact exact class-label and old anchor controls')
_actual=run(root/'experiments/ground_stage','arithmetic750.py').strip()
assert '143546' in _actual and 'c733286c047c0d7f4d0490bda7a08cbd74b1dbd85db31f2a4f60a1594b449aea' in _actual and 'c != len(c) verified' in _actual, _actual
print('PASS Loop64 fresh conditional arithmetic branch')
_actual=run(root/'experiments/ground_stage','additivity758.py').strip()
assert '16140' in _actual and '45831' in _actual and '400 polynomial base-change' in _actual and 'PASS' in _actual
print('PASS Loop65 binary ordinary capped arithmetic',_actual)
_actual=run(root/'experiments/ground_stage','powsat755.py').strip()
assert '133060' in _actual and '266000' in _actual and '2974' in _actual and 'large binary degree pairs' in _actual, _actual
print('PASS Loop65 native stopping-rescale arithmetic',_actual)
_actual=run(root/'experiments/ground_stage','treewidth766.py').strip()
assert '368 native raw controls' in _actual and '162 YES' in _actual and 'PASS' in _actual
print('PASS Loop66 primal treewidth native controls',_actual)
_actual=run(root/'experiments/ground_stage','incidence766.py').strip()
assert '288 native tests' in _actual and '138 YES' in _actual and 'PASS' in _actual
print('PASS Loop66 incidence treewidth native controls',_actual)
_actual=run(root/'experiments','pad764.py').strip()
assert '99923' in _actual.replace(',','') and '5264' in _actual.replace(',','') and '31024' in _actual.replace(',',''), _actual
print('PASS Loop66 genuine padding control',_actual)
_actual=run(root/'experiments','traps765.py').strip()
assert '8748' in _actual.replace(',','') and '513' in _actual and 'PASS' in _actual, _actual
print('PASS Loop66 genuine state-trap control',_actual)
_actual=run(root/'experiments','speculative769.py').strip()
assert '1800' in _actual and '225' in _actual and 'PASS' in _actual
print('PASS Loop67 bounded speculation controls',_actual)
_actual=run(root/'experiments','closure772.py').strip()
assert '4,000' in _actual and '13,667' in _actual and 'PASS' in _actual
print('PASS Loop67 semantic closure controls',_actual)
_actual=run(root/'experiments','stabilize773.py').strip()
assert '359' in _actual and '159' in _actual and 'PASS' in _actual
print('PASS Loop67 compact terminal closure controls',_actual)
_actual=run(root/'experiments','scheduler770.py').strip()
assert '40 acyclic cases' in _actual and '171 full actual native runs' in _actual and 'PASS' in _actual
print('PASS Loop67 ready-key scheduling controls',_actual)
_actual=run(root/'experiments/ground_stage','normalize771.py').strip()
assert '72 explicit finite power-horizon' in _actual and '2000 binary-prefix' in _actual
print('PASS Loop67 finite normalization arithmetic',_actual)
_actual=run(root/'experiments','exposure776.py').strip()
assert '221' in _actual and '48401' in _actual.replace(',','') and 'PASS' in _actual, _actual
print('PASS Loop68 genuine exposure controls',_actual)
_actual=run(root/'experiments','stabilize777.py').strip()
assert '251' in _actual and '19067' in _actual and 'PASS' in _actual, _actual
print('PASS Loop68 speculative permanent closure',_actual)
_actual=run(root/'experiments','sparse779.py').strip()
assert '22176' in _actual.replace(',','') and '180' in _actual and '84' in _actual and 'PASS' in _actual, _actual
print('PASS Loop68 sparse-error padding controls',_actual)
_actual=run(root/'experiments/ground_stage','synthesis780.py').strip()
assert '280' in _actual and '18796' in _actual and 'PASS' in _actual, _actual
print('PASS Loop68 composed native synthesis controls',_actual)
if (root/'MASTER_CLAIMS.csv').exists():
    rows=list(csv.DictReader((root/'MASTER_CLAIMS.csv').open()))
    ids={r['id'] for r in rows}
    assert len(ids)==len(rows)
    assert all(r['id'] in ids for r in csv.DictReader((base/'claims.csv').open()))
    for row in rows:
        assert (root/row['record']).is_file(), row
        assert set(row['dependencies'].split()) <= ids, row
    from graphlib import TopologicalSorter
    import re
    assert all(None not in r and all(r[k] for k in r if k!='dependencies') for r in rows)
    ordered=tuple(TopologicalSorter({r['id']:r['dependencies'].split() for r in rows}).static_order())
    assert set(ordered)==ids
    print('PASS ledger',len(rows),'entries and acyclic dependencies')
    links=0
    for path in root.rglob('*.md'):
        if path.relative_to(root).parts[0] in ('baseline','tmp'): continue
        for dest in re.findall(r'\]\(([^) ]+)\)',path.read_text()):
            if ':' not in dest:
                assert (path.parent/dest.split('#')[0]).exists(),(path,dest)
                links+=1
    print('PASS local Markdown links',links)
if '--lean' in sys.argv:
    for name in ('Checks','Charge','Hybrid','Dialogue','Trace','Boundary','Choice','Circuits','Total','Parity','Ascent','Advice','Local','Clocks','Repair','Geometry','Windows','Batches','Traffic','Recovery','Restore','Funded','Interception','Frontier','Gates','Rewind','Selection','Exceptional','QuerySwitch','SurvivorDecoder','CommonProgress','EncodingCount','CompletionMultiplicity','BinomialRatio','PartialPathFill','CappedTrace','MomentSaturation','CongruenceGluing','SortedCongruence','ProductFingerprint','BooleanCubeDistance','MonomialComposition','ConditionalChoice','ConflictComponents','ConstructorWords','PrefixCapacity'):
        out=subprocess.check_output(['lean',f'proofs/{name}.lean'],cwd=root,text=True)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
    import os, tempfile
    with tempfile.TemporaryDirectory(prefix='atg-lean-') as compiled:
        for name in ('EncodingCount','CompletionMultiplicity','BinomialRatio','CappedTrace','ProductFingerprint','BooleanCubeDistance'):
            out=subprocess.check_output(['lean','-o',str(pathlib.Path(compiled)/(name+'.olean')),f'proofs/{name}.lean'],cwd=root,text=True)
            assert 'sorryAx' not in out and 'error:' not in out
        env=dict(os.environ)
        env['LEAN_PATH']=compiled+(os.pathsep+env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
        out=subprocess.check_output(['lean','proofs/ActivityMoment.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','proofs/CheckpointProjection.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','proofs/WidthTwoEnvelope.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','-o',str(pathlib.Path(compiled)/'AffineOneHot.olean'),'proofs/AffineOneHot.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','proofs/LatticeIncidence.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','proofs/SliceIncidence.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','-o',str(pathlib.Path(compiled)/'BooleanDerivative.olean'),'proofs/BooleanDerivative.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','proofs/DerivativeRank.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','proofs/ConflictPinSearch.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','proofs/PrefixCompletion.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','proofs/BinomialGaps.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','proofs/PolynomialRoots.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','proofs/LeadingMonomials.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
        out=subprocess.check_output(['lean','proofs/PatternInterpolation.lean'],cwd=root,text=True,env=env)
        assert 'sorryAx' not in out and 'error:' not in out
        print(out.strip())
print("PASS all requested controls")

