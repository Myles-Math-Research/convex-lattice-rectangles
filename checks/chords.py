"""Numerical check of the continuous second variation, independent of the
maximum-corner calculation. No quadrature value is used as a proof.
"""
from bisect import bisect_left, bisect_right
from math import cos, sin, pi, sqrt


def rows(epsilon, theta, n):
    # Inscribed polygon. Sample midpoints between the extremal y coordinates.
    m = 8*n
    P = []
    for k in range(m):
        t = 2*pi*k/m
        r = sqrt(1+2*epsilon*cos(4*t))
        P.append((r*cos(t-theta), r*sin(t-theta)))
    half = max(y for x,y in P)
    step = 2*half/n
    ends = [[] for _ in range(n)]
    for (x,y),(u,v) in zip(P,P[1:]+P[:1]):
        if y>v:
            x,y,u,v = u,v,x,y
        i = max(0,int((y+half)/step)-1)
        while i<n and (z := -half+(i+0.5)*step)<v:
            if z>=y:
                ends[i].append(x+(z-y)*(u-x)/(v-y))
            i += 1
    assert all(len(p)==2 for p in ends)
    return [tuple(sorted(p)) for p in ends], step


def overlap(segs):
    # Sorted left endpoints, prefix moments of all preceding right endpoints.
    # For [x,y], a previous end v contributes min(y-x, (v-x)_+)^2.
    ends = sorted(v for _,v in segs)
    n = len(ends)
    cnt, first, second = [0]*(n+1), [0.]*(n+1), [0.]*(n+1)
    def query(k):
        a = b = c = 0.
        while k:
            a += cnt[k]
            b += first[k]
            c += second[k]
            k -= k & -k
        return a,b,c
    value = 0.
    for j,(x,y) in enumerate(sorted(segs)):
        k = bisect_left(ends,y)
        a,b,c = query(k)
        d,e,f = query(bisect_right(ends,x))
        value += (2*(j-a)+1)*(y-x)**2 + 2*((c-f)-2*x*(b-e)+x*x*(a-d))
        k += 1
        while k<=n:
            cnt[k] += 1
            first[k] += y
            second[k] += y*y
            k += k & -k
    if n<=500:
        direct = sum(max(0.,min(b,d)-max(a,c))**2 for a,b in segs for c,d in segs)
        assert abs(direct-value)<1.e-8*value
    return value


def angular(epsilon, n, angles=6):
    total = 0.
    for i in range(angles):
        # The cos(4t) example is invariant under square symmetries.
        segs,step = rows(epsilon,(i+.5)*pi/(4*angles),n)
        value = overlap(segs)
        total += value*step*step
    return 2*pi*total/angles


def main():
    print("rows angles perturbation (C(disk)-C(trial))/(pi*eps^2), predicted limit 160/3")
    for n,angles in [(500,6),(1000,8),(4000,8),(12000,10)]:
        base = angular(0,n,angles)
        for eps in [.03,.015,.0075,.00375]:
            cost = (base-angular(eps,n,angles))/(pi*eps**2)
            print(n, angles, eps, f"{cost:.7f}",flush=True)
    print("Direct chord quadrature. Finite mesh and nonzero perturbation affect this value.")


if __name__ == "__main__":
    main()
