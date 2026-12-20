"""Replay all MB5 Lean tree literals against the strict, non-vacuous rules.
Python 3.10+ standard library. Run from any directory, no Lean binaries needed.
"""
from pathlib import Path
import collections, re, json, hashlib, random
here=Path(__file__).resolve().parent
src=here.parent/'lean'
def require(x, label):
    if not x: raise ValueError(label)
lines=[sum(1<<(s+i*d) for i in range(5)) for s in range(32) for d in range(1,9) if s+4*d<32]
require(len(lines)==len(set(lines))==112,'AP count')
full=2**32-1
def won(m): return any(m&L==L for L in lines)
def parse(b):
    file=src/f'Opening{b}.lean'
    raw=file.read_bytes()
    text=raw.decode('utf-8-sig')
    tables={}
    for name,s in re.findall(r'^def (t[01]+|dag) : Tree Node := (.+)$',text,re.M):
        # Read the actual child order in each definition. treeGet uses low bits first.
        tok=re.findall(r'\.node|\.leaf|t[01]+|\d+,\s*\d+,\s*\d+,\s*\[[0-9, ]*\]',s)
        it=iter(tok)
        def subtree():
            k=next(it)
            if k=='.node': return (subtree(),subtree())
            if k=='.leaf':
                m,o,x,*reply=map(int,re.findall(r'\d+',next(it)))
                return m,o,x,reply
            return tables[k]
        tables[name]=subtree()
        require(next(it,None) is None,'unparsed tokens')
    n=int(re.search(r'theorem opening_valid : checkRange dag 0 (\d+)',text)[1])
    def get(i):
        q=tables['dag']
        while len(q)==2:
            q=q[i%2]
            i//=2
        return q
    nodes=[get(i) for i in range(n)]
    require(len(set(map(id,nodes)))==n==text.count('.leaf'), 'missing or repeated nodes')
    return nodes,hashlib.sha256(raw).hexdigest()
def replay(nodes,b):
    require(nodes[-1][:2]==(0,1<<b),'root')
    tags=[0]*4
    deep=[]
    reachable={len(nodes)-1}
    for i in reversed(range(len(nodes))):
        m,o,x,rs=nodes[i]
        require(0<=m<=full and 0<=o<=full and m&o==0 and o.bit_count()==m.bit_count()+1,'turn')
        require(x<32 and not ((m|o)>>x&1),'occupied')
        after=m|(1<<x)
        free=[y for y in range(32) if not (after|o)>>y&1]
        require(free or won(after),'last move did not win')
        require(len(free)==len(rs),'reply count')
        for y,c in zip(free,rs):
            blocked=o|(1<<y)
            val,t=divmod(c,4)
            tags[t]+=1
            if t==0:
                require(val<112 and lines[val]&after==lines[val],'invalid immediate win')
            elif t==1:
                v,j=divmod(val,128)
                require(v<32 and j<112 and not lines[j]&blocked and lines[j]&~after==1<<v,'invalid completion')
            elif t==2:
                val,j=divmod(val,128)
                val,k=divmod(val,128)
                val,u=divmod(val,32)
                w,v=divmod(val,32)
                require(max(j,k)<112 and max(u,v,w)<32 and len({u,v,w})==3,'fork shape')
                require(not (lines[j]|lines[k])&blocked and lines[j]&~after==(1<<u|1<<v) and lines[k]&~after==(1<<u|1<<w),'fork squares')
                # Each of v and w remains available if Breaker chooses the other.
                require(not (after|blocked)&(1<<u|1<<v|1<<w),'blocked fork')
            else:
                require(val<i and nodes[val][:2]==(after,blocked),'child')
                if i in reachable:reachable.add(val)
    for i,(m,o,x,rs) in enumerate(nodes):
        deep.append(1 if won(m|1<<x) else 1+max(deep[c//4] if c%4==3 else [0,1,2][c%4] for c in rs))
    return dict(opening=b,nodes=len(nodes),reachable=len(reachable),replies=sum(tags),tags=tags,min_replies=min(len(r[-1]) for r in nodes),maker_moves_bound=deep[-1])
def main():
    rec=[]
    for b in range(16):
        nodes,digest=parse(b)
        info=replay(nodes,b)
        info['sha256']=digest
        print(info,flush=True)
        rec.append(info)
    rng=random.Random(142)
    while True:
        S=rng.sample(range(32),16)
        last=sum(1<<x for x in S)
        if not won(last):break
    m=last^(1<<S[0])
    o=full^last
    print('negative terminal example',m,o,S[0],last)
    def reject(bad,msg):
        try:replay(bad,15)
        except ValueError as exc:require(str(exc)==msg,(exc,msg))
        else:raise ValueError('accepted '+msg)
    _,_,x,r=nodes[-1]
    reject(nodes[:-1]+[(0,1<<15,15,r)],'occupied')
    reject(nodes[:-1]+[(0,1<<15,x,r[1:])],'reply count')
    reject(nodes[:-1]+[(0,1<<15,x,[4*len(nodes)+3]+r[1:])],'child')
    # Check the terminal rejection in the same replay loop using a second, unreachable node.
    try:replay([(m,o,S[0],[])]+[(u,v,w,[c+4 if c%4==3 else c for c in rs]) for u,v,w,rs in nodes],15)
    except ValueError as exc:require(str(exc)=='last move did not win',str(exc))
    else:raise ValueError('accepted terminal')
    # Use the line-free final board from issue 1. Exchange a Maker
    # square with a Breaker square that completes a line on the last move.
    draw=0x2718D599 | (1<<31)
    require(not won(draw) and draw.bit_count()==16, 'issue 1 draw')
    before,x=next((draw ^ (1<<i), j) for i in range(32) if draw>>i&1
                  for j in range(32) if not (draw>>j&1) and won((draw ^ (1<<i)) | (1<<j)))
    require(not won(before) and before.bit_count()==15, 'premature line')
    extra=(before, full ^ (before | (1<<x)), x, [])
    shifted=[(u,v,w,[c+4 if c%4==3 else c for c in rs]) for u,v,w,rs in nodes]
    replay([extra]+shifted,15)
    reject([(0x2718D599,0x58E72A66,31,[])]+shifted,'last move did not win')
    print('Terminal controls passed. Winning move',x,'from mask',before)
    total={key:sum(x[key] for x in rec) for key in ['nodes','reachable','replies']}
    total.update(min_replies=min(x['min_replies'] for x in rec),maker_moves_bound=max(x['maker_moves_bound'] for x in rec))
    print(total)
    require((total['nodes'], total['reachable'], total['replies'], total['min_replies']) == (79394,79394,1640486,4), 'unexpected counts')
if __name__=='__main__': main()
