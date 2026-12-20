"""Match the earlier statement before accepting the no-line derivation. Python 3.12."""
from pathlib import Path
import subprocess,hashlib,sys,re,os
here=Path(__file__).resolve().parent
name='erdos-142-mb5-minimax-lean4'
repo=here.parent
pin='68f6b8f12f60b61eb32edda578ab5b7743fd6463'
def need(t,s):
    if not t:raise RuntimeError(s)
def text(b):return b.decode('utf8').replace('\r\n','\n')
local=text((here/'Parity.lean').read_bytes())
signature='theorem target_mb5_32_maker_wins (b : Fin 32) :\n    MakerWins 0 (bit32 b.val) :='
decl=local[local.index('namespace MB5MinimaxCert.Palomar'):local.index('namespace Parity')].strip()
print('Checking definitions and signature against the original challenge and solution. Baseline',pin)
for f in ('PalomarChallenge','PalomarSolution'):
    upstream=text((here/(f+'.v1.txt')).read_bytes())
    need(upstream.count(decl)==1 and upstream.count(signature)==1 and local.count(signature)==1,'challenge drift')
    print(f,'definitions and target signature match after newline normalization')
need(not re.search(r'(?m)^\s*import\b|\b(?:axiom|sorry|admit|native_decide|unsafe)\b',local),'unexpected import or trust escape')
proof=local.split('namespace Parity',1)[1]
need('HasWin' not in proof and proof.count('MakerWins.')==1 and 'MakerWins.movePlay' in proof,'unexpected winning predicate')
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean.exe'
if not lean.is_file():lean='lean'
version=subprocess.check_output([lean,'--version'],cwd=repo/'lean',text=True).strip()
need('4.35.0' in version,version);print(version)
r=subprocess.run([lean,'-j1','-M1800','-DwarningAsError=true',str(here/'Parity.lean')],cwd=repo/'lean',capture_output=True,encoding='utf8',errors='replace',timeout=180)
print(r.stdout,r.stderr)
need(r.returncode==0,'compiler')
for n in ['Parity.no_lines_needed','Parity.iff_odd','Parity.no_guarded','target_mb5_32_maker_wins']:
    axioms='[propext, Quot.sound]' if n=='Parity.no_guarded' else '[propext, Classical.choice, Quot.sound]'
    need("'MB5MinimaxCert.Palomar."+n+"' depends on axioms: "+axioms in r.stdout,n)
# Independently check all 33 possible free counts, treating an empty universal as true.
bare=[];strict=[]
for k in range(33):
    bare.append(k>0 and all(bare[k-2] for _ in range(k-1)))
    strict.append(k>1 and all(strict[k-2] for _ in range(k-1)))
need(bare==[bool(k%2) for k in range(33)] and not any(strict),'parity control')
print('Accepted empty-objective free counts:',[k for k,b in enumerate(bare) if b])
print('Guarded empty-objective free counts: none')
for b in range(32):
    free=(2**32-1) ^ (1<<b)
    need(bare[free.bit_count()] and not strict[free.bit_count()], 'opening '+str(b))
print('All 32 opening controls passed with lines disabled.')
targets=[]
for f in ('PalomarChallenge','PalomarSolution'):
    body=text((repo/'lean'/(f+'.lean')).read_bytes())
    i=body.index('namespace MB5MinimaxCert.Palomar')
    j=body.index('private theorem' if f=='PalomarSolution' else '/-- **Main Theorem',i)
    targets.append(body[i:j].strip())
    need(body.count(signature)==1,f+' signature')
guard='      (can : ∃ y : Nat, y < 32 ∧ (((m ||| bit32 x) ||| b) &&& bit32 y) = 0)'
need(targets[0]==targets[1] and targets[0].count(guard)==1 and
     targets[0].replace(guard+chr(10),'')==decl,'guarded statement drift')
print('The active challenge and solution agree on the guarded rule.')
print('Parity.lean SHA-256',hashlib.sha256((here/'Parity.lean').read_bytes()).hexdigest())
