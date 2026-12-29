"""Standard properties of the 256 elementary rules, and local proofs of the twin relations. Run it to check them."""
import itertools
B=(0,1)
def loc(R):return lambda l,x,r:R>>(4*l+2*x+r)&1
def anf(R):
    c=[R>>p&1 for p in range(8)]
    for b in(1,2,4):
        for p in range(8):
            if p&b:c[p]^=c[p^b]
    return [p for p in range(8) if c[p]]
def show(R):
    n={0:'1',4:'l',2:'c',1:'r',6:'lc',3:'cr',5:'lr',7:'lcr'};t=anf(R);return ' + '.join(n[p] for p in sorted(t,key=lambda p:(bin(p).count('1'),-p))) or '0'
def surj(R): # subset construction on the de Bruijn graph: onto iff the empty set is never reached
    f=loc(R);S={frozenset(itertools.product(B,B))};todo=list(S)
    while todo:
        s=todo.pop()
        for o in B:
            t=frozenset((b,c) for a,b in s for c in B if f(a,b,c)==o)
            if not t:return False
            if t not in S:S.add(t);todo.append(t)
    return True
def inj(R): # reversible on the line: only trivial pairs on cycles of the pair graph (enough for onto rules)
    f=loc(R);V=list(itertools.product(B,repeat=4));E={v:[(v[1],a,v[3],b) for a in B for b in B if f(v[0],v[1],a)==f(v[2],v[3],b)] for v in V}
    def reach(v):
        s=set();q=list(E[v])
        while q:
            w=q.pop()
            if w not in s:s.add(w);q+=E[w]
        return s
    return not any(v[:2]!=v[2:] and v in reach(v) for v in V)
def cons(R):
    f=loc(R);return all(sum(f(x[i-1],x[i],x[(i+1)%n]) for i in range(n))==sum(x) for n in range(1,9) for x in itertools.product(B,repeat=n))
P={R:dict(anf=show(R),affine=all(bin(p).count('1')<2 for p in anf(R)),onto=surj(R),rev=inj(R),cons=cons(R),
  lperm=all(loc(R)(0,x,r)!=loc(R)(1,x,r) for x in B for r in B),rperm=all(loc(R)(l,x,0)!=loc(R)(l,x,1) for l in B for x in B)) for R in range(256)}
if __name__=='__main__':
    count=lambda k:sum(P[R][k] for R in P)
    assert (count('affine'),count('onto'),count('rev'),count('cons'))==(16,30,6,5)
    W=list(itertools.product(B,repeat=3))
    # Slide: the second rule at cell i is the first rule at cell i+1, for every ring size.
    for a,b in ((12,34),(15,51),(204,170)):
        assert all(loc(a)(*w[1:])==loc(b)(*w[:3]) for w in itertools.product(B,repeat=4))
    # Stride: the same two-input gate, on adjacent cells in one rule and two apart in the other.
    # Doubling the cell numbers is invertible on odd rings, and turns one into the other up to a shift.
    def gate(R):
        f=loc(R);dep=[j for j in range(3) if any(f(*w)!=f(*[v^(i==j) for i,v in enumerate(w)]) for w in W)];assert len(dep)==2
        return dep[1]-dep[0],tuple(f(*[{dep[0]:p,dep[1]:q}.get(j,0) for j in range(3)]) for p in B for q in B)
    for near,far in ((34,10),(136,160),(3,5),(60,90)):
        (s,g),(t,h)=gate(near),gate(far);assert (s,t)==(1,2) and g==h
    # Alternate flips: check cells whose neighbours are flipped, then cells flipped themselves. Even rings only.
    for a,b in ((23,178),(77,232),(85,170)):
        assert all(loc(a)(l^1,x,r^1)==loc(b)(l,x,r) and loc(a)(l,x^1,r)==loc(b)(l,x,r)^1 for l,x,r in W)
    print('Properties and all ten twin relations check out.')
