"""Independent finite checks for the disclosed-round constructions, using only Python's standard library."""
from fractions import Fraction as Q
from itertools import combinations, product


def pay(S, t):
    # k, i, j are numbered 0, 1, 2. Only nonempty sets of deviations.
    k,i,j=range(3)
    h = t[k]/2 if not t[i] else Q(0)
    b = (t[i]+h)/2
    if S == {i}:
        return {i:t[i], k:h, j:1-t[i]-h}
    if S == {k}:
        return {k:t[k],i:1-t[k]}
    if len(S) == 1:
        d = next(iter(S))
        return {d:t[d], k:1-t[d]}
    if i in S and j in S:
        return {i:b, j:1-b}
    if S == {i,k}:
        return {i:1-h,k:h}
    assert S == {j,k}
    return {k:1}


def check(n, den):
    # Only the first three roles make simultaneous stay/leave decisions.
    # Check the pure payoff inequalities used to control arbitrary mixing.
    roles=range(3)
    exits=[frozenset(c) for d in range(1,4) for c in combinations(roles,d)]
    count=0
    for digits in product(range(den+1),repeat=n):
        if digits[0]==0 or sum(digits)>den:
            continue
        t=[Q(d,den) for d in digits]
        P={s:pay(s,t) for s in exits}
        B=P[frozenset([1,2])]
        eta=min([B[1]]+[1-t[x] for x in range(3,n)])
        u,v=Q(1,8*den),Q(1,2*den)
        assert 0 < u < eta and 0 < v < min(t[0],1-u)
        for s,p in P.items():
            assert sum(p.values())==1 and min(p.values())>=0
            assert sum(value>0 for value in p.values())<=2
            if len(s)==1:
                d=next(iter(s))
                assert p.get(d,0)==t[d]
            if {1,2}<=s:
                assert p==B and p.get(0,0)==0 and p[1]>0
            for d in roles:
                if d in s:
                    continue
                gain=P[s|{d}].get(d,0)-p.get(d,0)
                assert gain>=0
                if d==1 or (d==2 and 1 in s):
                    assert gain>0
                count+=1
        # A rival pays no untested role, even when mixed on a tie.
        for x in range(3,n):
            rival={x:t[x], 1:1-t[x]}
            assert rival[1]>=eta and not rival.get(0)
            assert all(not rival.get(y) for y in range(x+1,n))
        # When the total on the active players is fixed and the gate
        # passes, the only pure outcomes are all-stay and the fallback.
        for q in (t[:3], [sum(t[:3]),0,0], [0,sum(t[:3]),0], [0,0,sum(t[:3])]):
            laws={**P, frozenset():dict(enumerate(q))}
            for s,p in laws.items():
                if all(p.get(d,0)>=laws[s^{d}].get(d,0) for d in roles):
                    assert (not s and q==t[:3]) or p==B
    return count


def combine(F,G,r):
    if F=={r} or G=={r}:
        return frozenset([r])
    return F | G | {a|b for a in F for b in G if bool(a&r)==bool(b&r)}

def closure(k, edges_only=False):
    atoms=[1<<i for i in range(k)]
    work=[frozenset([a]) for a in atoms]
    seen=set(work)
    for i,f in enumerate(work):
        for g in work[:i+1]:
            for r in atoms:
                h=combine(f,g,r)
                if edges_only and any(x.bit_count()>2 for x in h):
                    continue
                if h not in seen:
                    work.append(h)
                    seen.add(h)
    return seen

def graph_families(k):
    """Enumerate labeled stars and two centers with optional center edge."""
    atoms={1<<i for i in range(k)}
    for size in range(1,k+1):
        for subset in combinations(atoms,size):
            vertices=set(subset)
            for center in vertices:
                yield frozenset(vertices | {center|x for x in vertices})
            for a,b in combinations(vertices,2):
                if size<3:
                    continue
                arms={c|x for c in (a,b) for x in vertices-{a,b}}
                yield frozenset(vertices|arms)
                yield frozenset(vertices|arms|{a|b})


if __name__=='__main__':
    for n in range(3,7):
        print(n,'roles, unilateral inequalities checked:',check(n,6))
    for n in range(2,5):
        values=closure(n)
        print(n,'roles, distinct public distribution sets:',len(values))
        assert len(values)=={2:2,3:11,4:89}[n]
        for family in values:
            for face in family:
                assert all(x in family for x in range(1,face) if x & face == x)
            vertices=[x for x in family if x.bit_count()==1]
            for u,v in combinations(vertices,2):
                assert any((u|w) in family and (v|w) in family for w in vertices)
        if n>=3:
            assert frozenset(range(1,2**n-1)) in values
            assert frozenset(range(1,2**n)) in values
    path=frozenset([1,2,4,8,3,6,12])
    assert path not in values
    for n in range(3,7):
        # Nonabsorbing gates preserve both children. An absorbing gate
        # can be replaced by a leaf, so filtering by face size is exact.
        graphs=closure(n,edges_only=True)
        assert graphs==set(graph_families(n))
        print(n,'roles, distinct graphs without higher faces:',len(graphs))
