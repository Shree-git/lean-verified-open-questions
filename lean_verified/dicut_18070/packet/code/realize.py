# Landau realization by path reversal (independent of any formula); prints adjacency matrices.
import sys, itertools, collections
def realize(d):
    n=len(d); A=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n): A[j][i]=1   # start: higher index beats lower
    def outd(v): return sum(A[v])
    while True:
        ex=[v for v in range(n) if outd(v)>d[v]]
        if not ex: break
        s=ex[0]; par={s:None}; q=collections.deque([s]); tgt=None
        while q:
            u=q.popleft()
            if outd(u)<d[u]: tgt=u; break
            for w in range(n):
                if A[u][w] and w not in par: par[w]=u; q.append(w)
        assert tgt is not None, "not a score sequence"
        w=tgt
        while par[w] is not None:
            u=par[w]; A[u][w]=0; A[w][u]=1; w=u
    assert all(outd(v)==d[v] for v in range(n))
    return A
for line in open(sys.argv[1]):
    if 'wit:' not in line: continue
    d=list(map(int,line.split('wit:')[1].split())); n=len(d)
    if n<3: continue
    A=realize(d); print(n); [print(*r) for r in A]
