from itertools import product,combinations

def enumerate_board(d):
    points=list(product(range(3),repeat=d)); edges=set()
    for x in points:
        for v in product((-1,0,1),repeat=d):
            if not any(v):continue
            line=[tuple(a+i*b for a,b in zip(x,v)) for i in range(3)]
            if all(0<=a<3 for a in line[-1]):
                edges.update(tuple(sorted((points.index(p),points.index(q)))) for p,q in combinations(line,2))
    return points,edges

if __name__=='__main__':
    from scipy.optimize import milp,Bounds,LinearConstraint
    from scipy.sparse import coo_matrix
    import numpy as np
    for d in (1,2,3,4):
        p,e=enumerate_board(d)
        coords=[(i,j) for i,edge in enumerate(e) for j in edge]
        r,c=zip(*coords);A=coo_matrix((np.ones(len(r)),(r,c)),shape=(len(e),len(p))).tocsr()
        q=milp(-np.ones(len(p)),integrality=np.ones(len(p)),bounds=Bounds(0,1),constraints=LinearConstraint(A, -np.inf, 1),options={'time_limit':90.0})
        print(d,q.status,None if q.x is None else [p[i] for i in range(len(p)) if q.x[i]>.5],q.mip_gap,flush=True)
