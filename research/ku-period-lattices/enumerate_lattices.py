"""Test all finite-index translation lattices of the square grid, up to symmetries."""
import argparse,itertools,math,pathlib,subprocess,tempfile,time,os
from concurrent.futures import ThreadPoolExecutor

def hnf_symmetry(w,h,s):
    # (w,0) and (-s,h) generate the lattice. Axis reflection negates s.
    if s==0:return min((w,h,0),(h,w,0))
    d=math.gcd(w,s)
    # Smallest positive period in y is h*w/d; after swapping axes the new height is d.
    v=(-pow(s//d,-1,w//d))%(w//d)
    sw=h*(w//d); ss=(-v*h)%sw
    return min((w,h,s),(w,h,-s%w),(sw,d,ss),(sw,d,-ss%sw))

def cells(w,h,s,x,y):
    q,r=divmod(y,h)
    return r*w+(x+q*s)%w

def all_windows(w,h,s):
    n=w*h
    win=set()
    for x,y in itertools.product(range(w),range(h)):
        for dx,dy in [(1,0),(0,1),(1,1),(-1,1)]:
            seq=tuple(sorted(cells(w,h,s,x+i*dx,y+i*dy) for i in range(6)))
            win.add(seq)
    return sorted(win)

def solve(arg):
    w,h,s,timeout,*options=arg
    mask=options[0] if options else None
    if (w,h,s)==(12,6,6) and mask is None:
        parts=[solve((w,h,s,timeout,m)) for m in (3,5,9)]
        outcome='unsat' if all(r[3]=='unsat' for r in parts) else ('SAT' if any(r[3]=='SAT' for r in parts) else 'unknown')
        return w,h,s,outcome,round(sum(r[4] for r in parts),2)
    n=w*h;lim=(7*n-1)//18
    def order(dx,dy):return next(i for i in range(1,n+1) if cells(w,h,s,i*dx,i*dy)==0)
    for dx,dy in ((1,0),(0,1),(1,1),(-1,1)):
        k=order(dx,dy)
        if (n//k)*((k+2)//3)>lim:return w,h,s,'count',0
    seqs=all_windows(w,h,s)
    clauses=set()
    # Removing any one occurrence leaves at least one true literal, also for repeated cells.
    for seq in seqs:
        for i in range(6): clauses.add(tuple(1+t for t in sorted(set(seq[:i]+seq[i+1:]))))
    c=list(clauses)
    # Select a translate with a hole at the origin.
    c.append((1,))
    if mask is not None:
        # The special index-72 case has a minimum-weight row; see the reduction in README.md.
        for x in range(12):
            cell=x+1
            c.append((cell if (mask>>(x%6))&1 else -cell,))
    # Sum holes along cycles of the shortest useful direction, exposing the independent
    # ceiling bound in the global cardinality constraint.
    def cycle_delta(key):
        dx,dy=key;k=order(dx,dy)
        return n//k*((k+2)//3),-k
    dx,dy=max(((1,0),(0,1),(1,1),(-1,1)),key=cycle_delta)
    cycles=[];remaining=set(range(n))
    while remaining:
        i=min(remaining);x=i%w;y=i//w
        line=[cells(w,h,s,x+j*dx,y+j*dy)+1 for j in range(order(dx,dy))]
        remaining-=set(t-1 for t in line);cycles.append(line)
    nv=n
    def count(vs,cap):
        nonlocal nv
        last=[]
        for v in vs:
            now=list(range(nv+1,nv+1+min(len(last)+1,cap)));nv+=len(now)
            c.append((-v,now[0]))
            for j,z in enumerate(last):
                c.append((-z,now[j]))
                if j+1<len(now): c.append((-z,-v,now[j+1]))
            last=now
        return last
    lo=(len(cycles[0])+2)//3
    excess=lim-len(cycles)*lo
    extra=[]
    for vs in cycles:
        cnt=count(vs,min(len(vs),lo+excess+1))
        if len(cnt)>lo+excess:c.append((-cnt[-1],))
        extra.extend(cnt[lo:lo+excess])
    if len(extra)>excess:c.append((-count(extra,excess+1)[-1],))
    with tempfile.NamedTemporaryFile(mode='w',suffix='.cnf') as fp:
        fp.write(f'p cnf {nv} {len(c)}\n')
        for cl in c:fp.write(' '.join(map(str,cl))+' 0\n')
        fp.flush()
        t0=time.monotonic()
        try:r=subprocess.run([os.environ.get('CADICAL','cadical'),'-q','--check','--checkproof=2',fp.name],capture_output=True,text=True,timeout=timeout)
        except subprocess.TimeoutExpired:return w,h,s,'unknown',round(time.monotonic()-t0,2)
    if r.returncode==10:
        bits={int(lit)-1 for l in r.stdout.splitlines() if l.startswith('v ') for lit in l[2:].split() if 0<int(lit)<=n}
        assert len(bits)<=lim and all(sum(i in bits for i in seq)>=2 for seq in seqs)
        pathlib.Path(f'witness-{w}-{h}-{s}.txt').write_text(' '.join(map(str,sorted(bits))))
        return w,h,s,'SAT',round(time.monotonic()-t0,2)
    assert r.returncode==20,(r.returncode,r.stderr,r.stdout[-400:])
    return w,h,s,'unsat',round(time.monotonic()-t0,2)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('first',type=int);p.add_argument('last',type=int);p.add_argument('--time',type=float,default=2);p.add_argument('--jobs',type=int,default=3);p.add_argument('--retry');args=p.parse_args()
    if args.retry:
        jobs=[(*map(int,l.split()[:3]),args.time) for l in pathlib.Path(args.retry).read_text().splitlines() if len(l.split())==5 and l.split()[3]=='unknown' and args.first<=int(l.split()[0])*int(l.split()[1])<=args.last]
    else:
        jobs=[(w,n//w,s,args.time) for n in range(args.first,args.last+1) for w in range(1,n+1) if n%w==0 for s in range(w) if hnf_symmetry(w,n//w,s)==(w,n//w,s)]
    with ThreadPoolExecutor(args.jobs) as pool:
        for row in pool.map(solve,jobs):print(*row,flush=True)
