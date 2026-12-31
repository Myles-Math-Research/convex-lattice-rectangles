"""Independent numerical checks of the finite parts and variations.

Python standard library. None of the floating-point tests is used as a proof.
The square reference is Babichev and Babichev, arXiv:2604.22456v2, Theorem 22.
"""
from math import atan, cos, exp, fsum, log, pi, sin, sqrt

Z = pi**2/6
LOG2 = log(2.0)
EULER = 0.5772156649015328606


def zeta_prime(n=30000):
    # Integral test with endpoint correction for -log(x)/x^2 on [n,infinity).
    return -fsum(log(i)/i**2 for i in range(1, n)) - (log(n)+1)/n - log(n)/(2*n*n)


def grid_reference():
    c = 4*LOG2-1
    b = (-c*zeta_prime()/(6*Z**2) +
         (24*c*EULER+72*LOG2**2-76*LOG2+1)/(12*pi**2) - 1/4)
    return c/pi**2, b


def log_moment_grid(n=400):
    # Fold the directions of x and v to octants with slopes t and s.
    # W(x,v) as a function of the product radius is (1-p*r)(1-q*r)
    # up to 1/p. Integrate r log(r) exactly, then use midpoint quadrature.
    total = 0.
    for i in range(n):
        t = (i+0.5)/n
        for j in range(n):
            s = (j+0.5)/n
            d = 1+t*s
            a = (t+s)/d
            p = d/sqrt((1+t*t)*(1+s*s))
            total += ((7*a-20)/144 - (2-a)*log(p)/12)/(d*d)
    return total*64/n**2


def log_moment_disk():
    # 32*pi * integral_0^1 t atanh(t) (log(2*t) - 3/4) dt
    return 32*pi*(LOG2/2+pi*pi/16-9/8)


def finite_parts(R, modes=8):
    # Radial cutoff, summing only one octant. Include the axes exactly
    # for L, remove them exactly for M. Harmonics use no angular subtraction.
    grid, disk = 0., 0.
    harmonics = [0.]*modes
    for x in range(1, R+1):
        grid += 4/x**2
        disk += 32/x**2
        for i in range(modes):
            harmonics[i] += 4/x**2
        for y in range(1, min(x, int(sqrt(R*R-x*x)))+1):
            weight = (4 if x == y else 8)/(x*x+y*y)
            t = y/x
            angle = atan(t)
            c, s = cos(angle), sin(angle)
            Lg = (1+t*t)*(3-t)/(3*(1+t))
            Md = 2*pi*((angle-c*s)/(s*s)+(pi/2-angle-c*s)/(c*c))
            grid += weight*2*Lg
            disk += weight*(8+Md)
            for i in range(modes):
                harmonics[i] += weight*cos(4*(i+1)*angle)
    Cg, Cd = 8*(4*LOG2-1)/3, 16*pi
    grid -= 2*Cg*log(R)
    disk -= 2*Cd*log(R)
    # Tail of the missing axes in the finite part of M.
    tail = 1/R-0.5/R**2+1/(6*R**3)
    return grid-4*tail, disk-4*pi*pi*tail, harmonics


def eigen(n):
    # Integrate the difference of two consecutive cosines against |cot(s/2)|.
    return sum(32/(j if j%2 else j-1) for j in range(2, n+1))


def theta_fourth():
    # Poisson duality reduces both parts to the exponentially convergent
    # integral from 1 to infinity with weight t^2+t.
    def term(x, y):
        a = pi*(x*x+y*y)
        P = x**4-6*x*x*y*y+y**4
        return P*exp(-a)*(2/a+3/a**2+2/a**3)
    return (pi**3/2)*fsum(term(i, j) for i in range(-7, 8) for j in range(-7, 8) if i or j)


def ellipse_loss(u, n=1200):
    # Completely different check of the n=2 second variation. In coordinates
    # of fixed area the ellipse has row [-h(y)+u*y, h(y)+u*y].
    # Only pairs with |y+z| < |u|*(h(y)+h(z)) can lose interval overlap.
    # Integrate the change in squared overlap, with no polar corner selection.
    total = 0.
    for i in range(n):
        y = -1+(i+0.5)*2/n
        h = sqrt(1-y*y)
        low, high = max(-1., -y-2*u), min(1., -y+2*u)
        step = (high-low)/n
        loss = 0.
        for j in range(n):
            z = low+(j+0.5)*step
            k = sqrt(1-z*z)
            old = 2*min(h, k)
            new = min(old, max(0., h+k-u*abs(y-z)))
            loss += (old-new)*(old+new)
        total += step*loss
    return 2*total/n


def main():
    A, B = grid_reference()
    print("square grid coefficient of k^4 log k and coefficient of k^4", A, B)
    Igrid, Idisk, zp = log_moment_grid(), log_moment_disk(), zeta_prime()
    print("log moments, square and disk", Igrid, Idisk)
    print("cutoff  square_B  square_B-reference  disk_D0  cos4 finite part  g4  G_partial")
    for R in [64, 128, 256, 512, 1024]:
        grid, disk, modes = finite_parts(R)
        b = (grid+Igrid-8*(4*LOG2-1)/3*zp/Z)/(16*Z)
        D = disk+Idisk-16*pi*zp/Z
        h = [-32*v/(pi*(4*j*j-1)) for j,v in enumerate(modes,1)]
        G = pi*sum(v*v/(4*eigen(4*j)) for j,v in enumerate(h,1))
        print(f"{R:4d} {b:.9f} {b-B:+.4g} {D:.7f} {modes[0]:.7f} {h[0]/(2*eigen(4)):.7f} {G:.7f}")
    coef = theta_fourth()
    print("cos4 via Gaussian theta transformation", coef)
    assert abs(b-B) < 2e-5 and abs(coef-modes[0]) < 0.002
    assert 0 < G and h[0] < 0
    for u in [.08, .04, .02, .01, .005, .0025, .00125, .000625]:
        val = ellipse_loss(u)/u**2
        print(f"ellipse shear {u:.6f} loss/u^2 {val:.7f} (prediction 8)")
    assert abs(val-8) < 0.01 and abs(eigen(2)-32) < 1e-12
    print("Numerical cross-checks passed. These rounded values are diagnostics.")


if __name__ == "__main__":
    main()
