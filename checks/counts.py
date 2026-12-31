"""Exact lattice counts. Use only the standard library (Python 3.11+)."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, log, pi


def diagonals(P):
    groups = Counter((x+u, y+v, (x-u)**2+(y-v)**2)
                     for (x,y),(u,v) in combinations(P, 2))
    return sum(comb(k, 2) for k in groups.values())


def row_pairs(P):
    rows = {}
    for x,y in P:
        rows.setdefault(y, set()).add(x)
    return sum(comb(len(A & B), 2) for A,B in combinations(rows.values(), 2))


def shifts(P):
    """No holes assumption needed. Use the unique positive frame.

    Pick the first side pointing into [0,pi/2), with the second side
    pointing 90 degrees counterclockwise. Count admissible origins at once.
    The blank strip between rows prevents spurious horizontal wraparound.
    """
    if not P:
        return 0, 0
    xs, ys = zip(*P)
    x0, y0 = min(xs), min(ys)
    W, H = max(xs)-x0, max(ys)-y0
    stride = 2*W+3
    bits = 0
    for x,y in P:
        bits |= 1 << (x-x0+stride*(y-y0))
    total = axis = 0
    for a in range(1, min(W,H)+1):
        for b in range(0, min(W,H)-a+1):
            if gcd(a,b) != 1:
                continue
            da, db = a+stride*b, stride*a-b
            for k in range(1, (W-b)//a+1):
                if k*b+a > H:
                    break
                origins = bits & (bits >> (k*da))
                if not origins:
                    continue
                count = (H-k*b)//a
                if b:
                    count = min(count, (W-k*a)//b)
                for j in range(1, count+1):
                    n = (origins & (origins >> (j*db))).bit_count()
                    total += n
                    if not b:
                        axis += n
    return total, axis


def signed(P):
    """Enumerate every signed primitive representation, including both signs."""
    counts = Counter()
    D = max(max(z)-min(z) for z in zip(*P))
    for a,b in product(range(-D,D+1), repeat=2):
        if gcd(a,b)!=1:
            continue
        n = D//max(abs(a),abs(b))
        for k in range(-n,n+1):
            if k==0:
                continue
            for x,y in P:
                A = (x+k*a,y+k*b)
                if A not in P:
                    continue
                for j in range(-n,n+1):
                    B,C = (x-j*b,y+j*a),(A[0]-j*b,A[1]+j*a)
                    if j and B in P and C in P:
                        counts[tuple(sorted(((x,y),A,B,C)))] += 1
    assert all(k == 16 for k in counts.values())
    return len(counts)


def sample(k, amplitude=Fraction(0)):
    """Exactly k^2 points in a disk or a fourfold perturbation.

    Center (1,101)/10^5. Radial square is 1-2*amplitude*cos(4 theta).
    The curvature numerator is at least 1-18*abs(amplitude)>0.
    Fraction comparisons are exact, including the last-point gap.
    """
    assert abs(amplitude) < Fraction(1,18)
    den = 100000
    def gauge(p):
        x,y = p[0]*den-1, p[1]*den-101
        s = x*x+y*y
        if not amplitude:
            return s
        harmonic = s*s-8*x*x*y*y
        return Fraction(s**3, s*s-2*amplitude*harmonic)
    grid = sorted(product(range(-k,k+1),repeat=2),key=gauge)
    n = k*k
    assert gauge(grid[n-1]) < gauge(grid[n])
    assert gauge(grid[n])*(1+2*abs(amplitude)) < ((k+1)*den-101)**2
    return set(grid[:n])


def test():
    # Exhaust all 512 subsets of a 3x3 grid. Includes missing intermediate points.
    tiles = list(product(range(3),repeat=2))
    for mask in range(512):
        P = {p for i,p in enumerate(tiles) if mask >> i & 1}
        assert shifts(P) == (diagonals(P),row_pairs(P))
    print("All 512 subsets of the 3 by 3 grid passed.")
    cases = {
        "square": set(product(range(6),repeat=2)),
        "disk": sample(6),
        "triangle": {(x,y) for x in range(9) for y in range(9-x)},
        "shear": {(x,2*x+y) for x in range(7) for y in range(5)},
        "two-rows": set(product(range(17),range(2))),
        "line": {(x,2*x) for x in range(7)},
    }
    for name,P in cases.items():
        count,axis = shifts(P)
        assert count == diagonals(P) == signed(P)
        assert axis == row_pairs(P)
        print(name, len(P), count, "rectangles,", 16*count, "signed codes")
    for m in [2, 10, 130, 511]:
        assert shifts(set(product(range(m),range(2)))) == (comb(m,2),)*2
        # A unimodular shear with two layers, separation 1/sqrt(26).
        if m <= 130:
            assert shifts({(x,5*x+y) for x in range(m) for y in [0,1]}) == (0,0)
    print("Thin rational strips passed.")
    expected = {9:(2044,1296,2004,1071),17:(35448,18496,35457,14768),
                18:(45665,23409,45534,18575),22:(110297,53361,110759,42244)}
    print("k square parallel disk parallel")
    for k in range(3,23):
        A,B = set(product(range(k),repeat=2)),sample(k)
        v = shifts(A)+shifts(B)
        assert v == (diagonals(A),row_pairs(A),diagonals(B),row_pairs(B))
        if k in expected:
            assert v == expected[k]
        print(k,*v)
    disk, example = sample(18), sample(18, Fraction(3443,100000))
    assert len(disk-example) == len(example-disk) == 11
    assert shifts(example) == (diagonals(example),row_pairs(example)) == (46086,20311)
    from pathlib import Path
    path = Path(__file__).resolve().parent.parent/"manuscript"/"example.tex"
    assert path.read_text(encoding="utf-8") == diagram(disk,example)
    print("Fourfold example and figure passed.")
    print("limiting disk/grid ratio", 6/(pi*(4*log(2)-1)))


def diagram(disk, example):
    out = [r"% Regenerated by checks/counts.py (diagram).",
           r"\setlength{\unitlength}{6.6pt}", r"\begin{picture}(22,22)"]
    for y in range(-10,11):
        xs = sorted(x for x,z in disk & example if y == z)
        if not xs:
            continue
        assert xs == list(range(xs[0],xs[-1]+1))
        out.append(r"\multiput(%d,%d)(1,0){%d}{\makebox(0,0){\rule{1.35pt}{1.35pt}}}" %
                   (11+xs[0],11+y,len(xs)))
    for points,mark in [(disk-example,r"\circ"),(example-disk,r"+")]:
        for x,y in sorted(points):
            out.append(r"\put(%d,%d){\makebox(0,0){$\scriptstyle %s$}}" % (11+x,11+y,mark))
    return "\n".join(out+[r"\end{picture}",""])


def compare():
    print("k N square disk fourfold fourfold-disk amplitude")
    for k in (9,17,18,22,32,48,64,96,128):
        H = log(k/(pi**0.5))
        # A rational approximation to the fourth mode alone.
        a = Fraction(round(7982/H),100000)
        A,B,C = set(product(range(k),repeat=2)),sample(k),sample(k,a)
        x,y,z = shifts(A)[0],shifts(B)[0],shifts(C)[0]
        if k <= 22:
            assert z == diagonals(C)
        print(k,k*k,x,y,z,z-y,a,flush=True)


if __name__ == "__main__":
    import sys
    test()
    if "--compare" in sys.argv:
        compare()
