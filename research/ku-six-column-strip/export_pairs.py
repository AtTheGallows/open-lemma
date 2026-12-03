import struct
"""Enumerate admissible joins of two listed tight paths."""
import sys
import numpy as np
sys.argv=['verify_credit.py','cert-nonnegative.txt','7','11']
import verify_credit as v

def words(n):
    paths=[[s] for s in v.tight]
    for _ in range(n):
        paths=[p+[t] for p in paths for t in v.tight[p[-1]]]
    return np.array([v.decode(p[0])+[s&63 for s in p[1:]] for p in paths],dtype=np.uint8)

def joined(n, collect=False, fout=None):
    row=words(n)
    m,h=row.shape
    tests=[]
    for dx,dy in [(1,0), (1,1), (-1,1)]:
        for x in range(12):
            if not 0<=x+5*dx<12 or (x<6)==(x+5*dx<6): continue
            for y in range(h-5*dy):
                lhs=np.zeros(m,dtype=np.uint8); rhs=lhs.copy()
                for j in range(6):
                    c=x+j*dx
                    a=lhs if c<6 else rhs
                    a+=(row[:,y+j*dy]>>(c%6))&1
                opts=[int.from_bytes(np.packbits(rhs>=q,bitorder='little'),'little') for q in (2,1)]
                tests.append((lhs,opts))
    # Each bit denotes one candidate right path.
    all_right=(1<<m)-1
    encoded=[v.encode(a[:5].tolist()) for a in row] if fout else []
    total=0
    pairs=[]
    for i in range(m):
        remaining=all_right
        for lhs,opts in tests:
            hits=int(lhs[i])
            if hits<2:
                remaining &= opts[hits]
                if not remaining:break
        total+=remaining.bit_count()
        if fout and remaining:
            left=v.encode(row[i,:5].tolist())
            for byte, bits in enumerate(remaining.to_bytes((m+7)//8,'little')):
                while bits:
                    b=bits & -bits
                    j=8*byte+b.bit_length()-1
                    fout.write(struct.pack("<II",left,encoded[j])); bits ^= b
        if collect:
            while remaining:
                bit=remaining & -remaining
                j=bit.bit_length()-1
                pairs.append([int(a)|(int(b)<<6) for a,b in zip(row[i],row[j])]);remaining ^= bit
    return pairs if collect else (m,total)
for k in [3,2]:
 with open(f"pairs{k}.bin","wb") as f: print(k,joined(k,fout=f),flush=True)
