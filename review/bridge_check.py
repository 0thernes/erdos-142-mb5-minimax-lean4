"""Replay the corrected game statement, including the proof that every mask matches the five point condition."""
from pathlib import Path
import tempfile, subprocess, hashlib, os, sys
here=Path(__file__).resolve().parent
def need(b,msg):
    if not b:raise RuntimeError(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run():
    local=here.parent/'lean'
    src=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else local
    compiler=Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean.exe'
    if not compiler.is_file():compiler='lean'
    version=subprocess.check_output([compiler,'--version'],cwd=src,text=True).strip()
    need('4.35.0' in version,'toolchain')
    print(version,flush=True)
    with tempfile.TemporaryDirectory(dir=here,prefix='match-') as d:
        work=Path(d)
        need(work.resolve().parent==here,'unexpected scratch directory')
        env=dict(os.environ,LEAN_PATH=os.pathsep.join((str(work),str(src/'.lake/build/lib/lean'))),LEAN_NUM_THREADS='1')
        for name in ['IntervalGame','Strict','MatchGame']:
            f=src/(name+'.lean')
            if name=='IntervalGame':need('\nimport ' not in f.read_text('utf8'),'imported assumption')
            r=subprocess.run([compiler,'-j1','-M3800','-DwarningAsError=true','-o',work/(name+'.olean'),f.name],cwd=src,env=env,capture_output=True,encoding='utf8',errors='replace',timeout=1200)
            print(name,sha(f),r.stdout,r.stderr,flush=True)
            need(r.returncode==0,name)
        for n in ('line_iff','rules_iff','interval_win'):
            axioms='[propext, Quot.sound]' if n!='interval_win' else '[propext, Classical.choice, Quot.sound]'
            need("'MatchGame."+n+"' depends on axioms: "+axioms in r.stdout,n)
    print('Both equivalences and the independent interval statement passed.')
if __name__=='__main__':run()
